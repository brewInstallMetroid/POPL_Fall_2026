# M4
- an implementation of M2 and the M3 type checking logic

## Tips!
1. Parse TLP does not need to be run all the time unless the .tlp changes.  It only really needs to run once
2. if the parser box is checked, it will rebuild the parser, this is costly, do it once unless .bnf or .spec files change
3. the transformer box will need to be checked basically all the time.
4. **TESTING ON TARGET MULTIPLE TARGET PROGRAMS REQUIRES NO BUILD!**

---

## Main Ideas
- main change: convert parse expressions to their SML equivalent

```sml

(* we need to establish a mapping between parse expressions and the representation of parse trees used by the TL system shown below. *)

datatype NODE_INFO = ...; (*ignored for now*)
datatype INODE = inode of string * NODE_INFO;
datatype ITREE = itree of INODE * ITREE list;

(* constructors *)
itree(rootNode, children);
itree( inode("root symbol", _), [child, child2, child3] );

(* stmtList ::= stmt;stmtList
 * [[stmt1;stmtList1]]*)
itree(inode("stmtList",_),[
        stmt1, (*stmt1 and stmtList1 are JUST VARIABLES! They will match anything, not just stmts and stmtlists*)
        itree(inode(";",_), []),
        stmtList1
    ]
)

```
#### Make sure to rename root directory before zipping!!!

- the file we are interested in running for M4 is the interpret.tlp program
    - view_tree.tlp just displays it, we need more
    - all interpret does is it takes the parse tree and hands it to your sml
    - in example below prog is the start symbol, **change file accordingly**
    - Model.printModel(result); can help a LOT

```tlp
module BasicView(precision = 0, verbosity=0)
strategy main:
    <prog>_in -> <prog>_in
    if sml.interpreter_execute(<prog>_in)
end // Module
```
```sml
(*corresponding sml*)
(*interpreter.sml*)
fun execute [programTree] =
    let 
        val tree0 - Strategic_Values.getTerm programTree
        val _ = TypeChecker.typeCheck(tree0,Model.initialModel);
        val _ = print("\n\n---------------type check passes\n\n");
        val result = Semantics.M(tree0,Model.initialModel);
    in
        print("\n\n\n====\n")
        Model.printModel(result);
        print("\n====\n\n\n")
    end
    | execute _ = raise Fail("Error in Interpreter.execute - this should never occur.")

(*model.sml*)
structure Model = 
struct
    fun getLeaf(term) = CONCRETE.leavesToStringRaw term
    datatype types = INT | BOOL | ERROR;
    datatype denotable_value = Boolean of bool
                             | Integer of int;
    type loc = int
    type env = (string * types * loc) list
    type store = (loc * denotable_value) list
    val initialModel = ( []:env, 0:loc, []:store)
end; (*struct*)

(*semantics.sml
 * DO NOT write everything in here and then try, program incrementally. *)
structure Semantics = 
struct
    open Model;
    open CONCRETE_REPRESENTATION;
    fun M(itree(inode("prog", _), [stmt_list]), m) = m
        | M(itree(inode(x_root,_), children), _) = raise Fail("\n\nIn M root = " ^ x_root  ^ "\n\n")
        | M _ = raise Fail("error in Semantics.M - this should never occur.")
end (*struct*)

(*typeChecker.sml*)
structure TypeChecker = 
struct
    open Model;
    open CONCRETE_REPRESENTATION;
    fun typeCheck(itree(inode("prog",_),[stmt_list]),m) = m
        | typeCheck(itree(inode(x_root,_),children),_) = raise Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")
        | typeCheck _ = raise Fail("Error in Model.typeCheck - this should never occur")
end (*struct*)

```


