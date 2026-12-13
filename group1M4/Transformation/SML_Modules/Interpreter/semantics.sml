(* =========================================================================================================== *)
structure Semantics =
struct

open Model; 
open CONCRETE_REPRESENTATION;

(* Notes copied from M3:
* The following tree structure, defined in the CONCERETE_REPRESENTATION structure, is used in the TL System:

    datatype NODE_INFO = info of { id : IntInf.int, line : int * int , column : int * int, label : string };
	datatype INODE = inode of string * NODE_INFO
	                 | ...  
															
	datatype ITREE = itree of INODE * ITREE list;
*)


(* =========================================================================================================== *)
(* Here is where you add the M and E (as well as any other) definitions you developed in M2. The primary challenge here
   is to translate the parse expression notation we used in M2 to the actual SML tree patterns used in the TL System. 
   
   Example:
   
   M1: <stmtList> ::= <stmt> ";" <stmList>
   
   M2: M( [[ stmt_1 ; stmtList_1 ]], m) = M(stmtList_1, M(stmt_1,m))
    
   M4: 
        M( itree(inode("stmtList",_),
                    [
                        stmt,       (* this is a regular variable in SML and has no other special meaning *)
                        semiColon,  (* this is a regular variable in SML and has no other special meaning *)
                        stmtList    (* this is a regular variable in SML and has no other special meaning *) 
                    ]
                ),
           m
           
        ) = M( stmtList, M(stmt, m) )  
        
        
        Note that the above M4 implementation will match ANY tree whose root is "stmtList" having three children.
        Such matches can be further constrained by explicitly exposing more of the tree structure.
        
        M( itree(inode("stmtList",_),
                    [
                        stmt,                       (* this is a regular variable in SML and has no other special meaning *)
                        itree(inode(";",_), [] ),   (* A semi-colon is a leaf node. All leaf nodes have an empty children list. *)
                        
                        stmtList                    (* this is a regular variable in SML and has no other special meaning *) 
                    ]
                ),
           m
           
        ) = M( stmtList, M(stmt, m) )  
        
        Note that the above M4 implementation will match ANY tree satisifying the following constraints:
            (1) the root is "stmtList"
            (2) the root has three children
            (3) the second child is a semi-colon   
end notes copied from M3 *)

(* =========================================================================================================== *)
(* Expressions. E returns (value, model) because ++ and -- can change the store.                               *)
(* =========================================================================================================== *)
(* code from Cale here. *)


(* =========================================================================================================== *)
(* Statements (M - a lot of this will be broken until Expressions are implemented)*)
(* =========================================================================================================== *)
(* may need some edits from Cale here! *)
fun M( itree(inode("prog",_), [ stmtList ]), m) = M(stmtList, m)

  | M( itree(inode("stmtList",_), [ stmtList, stmt ]), m) = M(stmt, M(stmtList, m))
  | M( itree(inode("stmtList",_), [ stmt ]), m) = M(stmt, m)
  | M( itree(inode("stmt",_), [ s ]), m) = M(s, m)

  | M( itree(inode("declaration",_), [ itree(inode(t,_), []), id, _ ]), m) =
        updateEnv(getLeaf(id), if t = "int" then INT else BOOL, m)

  | M( itree(inode("assignment",_), [ _, id, _, expression, _ ]), m) =
        let val (v, m1) = E(expression, m)
        in  update(getLeaf(id), v, m1) end

  | M( itree(inode("printStmt",_), [ _, expression, _ ]), m) =
        let val (v, m1) = E(expression, m)
        in  print((case v of
                       Integer i => Int.toString i
                     | Boolean b => Bool.toString b) ^ "\n");
            m1
        end

  (* CONTROL FLOW. (Chris) *)
  (* ---------- increment / decrement used as a statement ---------- *)
  | M( itree(inode("incDecStmt",_), [ decoratedId, _ ]), m) = #2 (incDec(decoratedId, m))

  (* ---------- block: inner names go out of scope on exit, outer updates are kept ---------- *)
  | M( itree(inode("block",_), [ _, stmtList, _ ]), m as (env0, _, _)) =
        restoreEnv(env0, M(stmtList, m))
  | M( itree(inode("block",_), [ _, _ ]), m) = m

  (* ---------- if ---------- *)
  | M( itree(inode("ifStmt",_), [ _, _, condition, _, thenBlock ]), m) =
        let val (v, m1) = E(condition, m)
        in  if toBool v then M(thenBlock, m1) else m1 end

  (* ---------- if / else ---------- *)
  | M( itree(inode("ifStmt",_), [ _, _, condition, _, thenBlock, _, elseBlock ]), m) =
        let val (v, m1) = E(condition, m)
        in  if toBool v then M(thenBlock, m1) else M(elseBlock, m1) end

  (* ---------- while ---------- *)
  | M( itree(inode("whileStmt",_), [ _, _, condition, _, body ]), m) =
        whileLoop(condition, body, m)

  (* ---------- for: initialize once, then test, body, step ---------- *)
  | M( itree(inode("forStmt",_), [ _, _, forInit, _, condition, _, step, _, body ]), m) =
        forLoop(condition, step, body, M(forInit, m))

  | M( itree(inode("forInit",_), [ _, id, _, expression ]), m) =
        let val (v, m1) = E(expression, m)
        in  update(getLeaf(id), v, m1) end

  (*existing error checking*)
  | M( itree(inode(x_root,_), _), _) = raise General.Fail("\n\nIn M root = " ^ x_root ^ "\n\n")
  | M _ = raise Fail("error in Semantics.M - this should never occur")
  (*end existing error checking*)

and whileLoop(condition, body, m) =
    let val (v, m1) = E(condition, m)
    in  if toBool v then whileLoop(condition, body, M(body, m1)) else m1 end

and forLoop(condition, step, body, m) =
    let val (v, m1) = E(condition, m)
    in  if toBool v then
            let val m2      = M(body, m1)
                val (_, m3) = incDec(step, m2)
            in  forLoop(condition, step, body, m3) end
        else m1
    end
  (* END CONTROL FLOW. *)

end (* struct *)
(* =========================================================================================================== *)
