(* =========================================================================================================== *)
structure Semantics =
struct


(* This makes contents of the Model structure directly accessible (i.e., the prefix "Model." is not needed. *)            
open Model; 
            
(* This makes the internal representation of parse trees directly accessible. *)            
open CONCRETE_REPRESENTATION;

(* The following tree structure, defined in the CONCERETE_REPRESENTATION structure, is used in the TL System:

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
*)

fun M(  itree(inode("prog",_), 
                [ 
                    stmt_list
                ] 
             ), 
        m
    ) = m
        
  | M(  itree(inode(x_root,_), children),_) = raise General.Fail("\n\nIn M root = " ^ x_root ^ "\n\n")
  
  | M _ = raise Fail("error in Semantics.M - this should never occur")

(* =========================================================================================================== *)
end (* struct *)
(* =========================================================================================================== *)



(*==================================================================*)
(*CONTROL FLOW.*)
(* This section must be uncommented and implemented to base logic once base logic is done.

(* Increment and decrement. Returns (value of the expression, new model).*)
fun bump(idTree, delta, m) = (*bump() is a helper so that I don't repeat myself below. delta is how the id is changing (either 1 or ~1)*)
    let val name = getLeaf(idTree)
        val old  = toInt(fetch(name, m))
    in  (old, old + delta, update(name, Integer(old + delta), m))
    end

fun incDec( itree(inode("decoratedId",_), [ itree(inode("++",_), []), id ]), m) =
        let val (_, new, m1) = bump(id, 1, m) in (Integer new, m1) end
  | incDec( itree(inode("decoratedId",_), [ itree(inode("--",_), []), id ]), m) =
        let val (_, new, m1) = bump(id, ~1, m) in (Integer new, m1) end
  | incDec( itree(inode("decoratedId",_), [ id, itree(inode("++",_), []) ]), m) =
        let val (old, _, m1) = bump(id, 1, m) in (Integer old, m1) end
  | incDec( itree(inode("decoratedId",_), [ id, itree(inode("--",_), []) ]), m) =
        let val (old, _, m1) = bump(id, ~1, m) in (Integer old, m1) end
  | incDec _ = raise Fail("error in Semantics.incDec")


(* if, while, for, block, etc.  WILL NEED TO GO IN STATEMENT FUN, so commented
* out for now *)

(*ifelsecomment  (* ---------- increment / decrement used as a statement ---------- *)
  | M( itree(inode("incDecStmt",_), [ decoratedId, _ ]), m) = #2 (incDec(decoratedId, m))

  (* ---------- block: locals are discarded on exit, outer updates are kept ---------- *)
  | M( itree(inode("block",_), [ _, stmtList, _ ]), m as (env0, a0, _)) =
        let val (_, _, s1) = M(stmtList, m)
        in  (env0, a0, List.filter (fn (l,_) => l < a0) s1) end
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

  | M( itree(inode(x_root,_), _), _) = raise General.Fail("\n\nIn M root = " ^ x_root ^ "\n\n")
  | M _ = raise Fail("error in Semantics.M - this should never occur")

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
    ifelsecomment*)

*)
(*==================================================================*)


