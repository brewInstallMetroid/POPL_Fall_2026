(* ============================================================================ *)
structure TypeChecker =
struct

open Model;
open CONCRETE_REPRESENTATION;
open Int;
open Bool;

(* Extract token text from an ITREE node *)
fun leafText tree = getLeaf tree

(* Check literal type for <value> ::= number | bool (or integer | boolean) *)
fun literalType valTree =
    let
        val raw = leafText valTree
    in
        if raw = "true" orelse raw = "false" then
            BOOL
        else if isSome (Int.fromString raw) then
            INT
        else
            ERROR
    end

(* ============================================================================ *)
(* Expression Type Checker: typeOf : ITREE * (env * loc * store) -> types      *)
(* ============================================================================ *)

(* <expression> ::= <logicalOr> *)
fun typeOf( itree(inode("expression", _), [ logicalOr1 ]), m0 ) =
    typeOf(logicalOr1, m0)

(* <logicalOr> ::= <logicalOr> or <logicalAnd> | <logicalAnd> *)
  | typeOf( itree(inode("logicalOr", _), [ logicalOr1, itree(inode("or", _), []), logicalAnd1 ]), m0 ) =
    if typeOf(logicalOr1, m0) = BOOL andalso typeOf(logicalAnd1, m0) = BOOL then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("logicalOr", _), [ logicalAnd1 ]), m0 ) =
    typeOf(logicalAnd1, m0)

(* <logicalAnd> ::= <logicalAnd> and <logicalNot> | <logicalNot> *)
  | typeOf( itree(inode("logicalAnd", _), [ logicalAnd1, itree(inode("and", _), []), logicalNot1 ]), m0 ) =
    if typeOf(logicalAnd1, m0) = BOOL andalso typeOf(logicalNot1, m0) = BOOL then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("logicalAnd", _), [ logicalNot1 ]), m0 ) =
    typeOf(logicalNot1, m0)

(* <logicalNot> ::= not <logicalNot> | <equality> *)
  | typeOf( itree(inode("logicalNot", _), [ itree(inode("not", _), []), logicalNot1 ]), m0 ) =
    if typeOf(logicalNot1, m0) = BOOL then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("logicalNot", _), [ equality1 ]), m0 ) =
    typeOf(equality1, m0)

(* <equality> ::= <equality> = <relational> | <equality> != <relational> | <relational> *)
  | typeOf( itree(inode("equality", _), [ equality1, itree(inode("=", _), []), relational1 ]), m0 ) =
    let
        val t1 = typeOf(equality1, m0)
        val t2 = typeOf(relational1, m0)
    in
        if t1 = t2 andalso (t1 = INT orelse t1 = BOOL) then
            BOOL
        else
            ERROR
    end
  | typeOf( itree(inode("equality", _), [ equality1, itree(inode("!=", _), []), relational1 ]), m0 ) =
    let
        val t1 = typeOf(equality1, m0)
        val t2 = typeOf(relational1, m0)
    in
        if t1 = t2 andalso (t1 = INT orelse t1 = BOOL) then
            BOOL
        else
            ERROR
    end
  | typeOf( itree(inode("equality", _), [ relational1 ]), m0 ) =
    typeOf(relational1, m0)

(* <relational> ::= <expr> < <expr> | <expr> > <expr> | <expr> <= <expr> | <expr> >= <expr> | <expr> *)
  | typeOf( itree(inode("relational", _), [ expr1, itree(inode("<", _), []), expr2 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(expr2, m0) = INT then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("relational", _), [ expr1, itree(inode(">", _), []), expr2 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(expr2, m0) = INT then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("relational", _), [ expr1, itree(inode("<=", _), []), expr2 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(expr2, m0) = INT then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("relational", _), [ expr1, itree(inode(">=", _), []), expr2 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(expr2, m0) = INT then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("relational", _), [ expr1 ]), m0 ) =
    typeOf(expr1, m0)

(* <expr> ::= <expr> + <term> | <expr> - <term> | <term> *)
  | typeOf( itree(inode("expr", _), [ expr1, itree(inode("+", _), []), term1 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(term1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("expr", _), [ expr1, itree(inode("-", _), []), term1 ]), m0 ) =
    if typeOf(expr1, m0) = INT andalso typeOf(term1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("expr", _), [ term1 ]), m0 ) =
    typeOf(term1, m0)

(* <term> ::= <term> * <unary> | <term> div <unary> | <term> mod <unary> | <unary> *)
  | typeOf( itree(inode("term", _), [ term1, itree(inode("*", _), []), unary1 ]), m0 ) =
    if typeOf(term1, m0) = INT andalso typeOf(unary1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("term", _), [ term1, itree(inode("div", _), []), unary1 ]), m0 ) =
    if typeOf(term1, m0) = INT andalso typeOf(unary1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("term", _), [ term1, itree(inode("mod", _), []), unary1 ]), m0 ) =
    if typeOf(term1, m0) = INT andalso typeOf(unary1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("term", _), [ unary1 ]), m0 ) =
    typeOf(unary1, m0)

(* <unary> ::= - <unary> | not <unary> | <exponent> *)
  | typeOf( itree(inode("unary", _), [ itree(inode("-", _), []), unary1 ]), m0 ) =
    if typeOf(unary1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("unary", _), [ itree(inode("not", _), []), unary1 ]), m0 ) =
    if typeOf(unary1, m0) = BOOL then
        BOOL
    else
        ERROR
  | typeOf( itree(inode("unary", _), [ exponent1 ]), m0 ) =
    typeOf(exponent1, m0)

(* <exponent> ::= <base> ^ <exponent> | <base> *)
  | typeOf( itree(inode("exponent", _), [ base1, itree(inode("^", _), []), exponent1 ]), m0 ) =
    if typeOf(base1, m0) = INT andalso typeOf(exponent1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("exponent", _), [ base1 ]), m0 ) =
    typeOf(base1, m0)

(* <base> ::= ( <expression> ) | | <expression> | | id | <decoratedId> | <value> *)
  | typeOf( itree(inode("base", _), [ itree(inode("(", _), []), expression1, itree(inode(")", _), []) ]), m0 ) =
    typeOf(expression1, m0)
  | typeOf( itree(inode("base", _), [ itree(inode("|", _), []), expression1, itree(inode("|", _), []) ]), m0 ) =
    if typeOf(expression1, m0) = INT then
        INT
    else
        ERROR
  | typeOf( itree(inode("base", _), [ id1 ]), m0 ) =
    getType(leafText id1, m0)
  | typeOf( itree(inode("base", _), [ decoratedId1 ]), m0 ) =
    typeOf(decoratedId1, m0)
  | typeOf( itree(inode("base", _), [ value1 ]), m0 ) =
    typeOf(value1, m0)

(* <decoratedId> ::= ++ id | -- id | id ++ | id -- *)
  | typeOf( itree(inode("decoratedId", _), [ itree(inode("++", _), []), id1 ]), m0 ) =
    if getType(leafText id1, m0) = INT then INT else ERROR
  | typeOf( itree(inode("decoratedId", _), [ itree(inode("--", _), []), id1 ]), m0 ) =
    if getType(leafText id1, m0) = INT then INT else ERROR
  | typeOf( itree(inode("decoratedId", _), [ id1, itree(inode("++", _), []) ]), m0 ) =
    if getType(leafText id1, m0) = INT then INT else ERROR
  | typeOf( itree(inode("decoratedId", _), [ id1, itree(inode("--", _), []) ]), m0 ) =
    if getType(leafText id1, m0) = INT then INT else ERROR

(* <value> ::= number | bool *)
  | typeOf( itree(inode("value", _), [ val1 ]), _ ) =
    literalType val1
  | typeOf( itree(inode(x_root, _), _), _ ) =
    raise Fail("\n\nIn typeOf root = " ^ x_root ^ "\n\n")
  | typeOf _ =
    raise Fail("Error in TypeChecker.typeOf - this should never occur")


(* ============================================================================ *)
(* Statement Type Checker: typeCheck : ITREE * (env * loc * store) -> (env * loc * store) *)
(* ============================================================================ *)

(* <program> ::= <stmtList> *)
and typeCheck( itree(inode("prog", _), [ stmtList1 ]), m0 ) =
    typeCheck(stmtList1, m0)
  | typeCheck( itree(inode("program", _), [ stmtList1 ]), m0 ) =
    typeCheck(stmtList1, m0)

(* <stmtList> ::= <stmt> <stmtList> | epsilon *)
  | typeCheck( itree(inode("stmtList", _), [ stmt1, stmtList1 ]), m0 ) =
    typeCheck(stmtList1, typeCheck(stmt1, m0))
  | typeCheck( itree(inode("stmtList", _), []), m0 ) =
    m0

(* <stmt> ::= <declaration> | <assignment> | <ifStmt> | <whileStmt>
            | <forStmt> | <block> | <printStmt> | <incDecStmt> *)
  | typeCheck( itree(inode("stmt", _), [ innerStmt ]), m0 ) =
    typeCheck(innerStmt, m0)

(* <declaration> ::= int id; | bool id; *)
  | typeCheck( itree(inode("declaration", _), [ itree(inode("int", _), []), id1, itree(inode(";", _), []) ]), m0 ) =
    let
        val name = leafText id1
    in
        if isDeclared(name, m0) then
            raise Fail("Duplicate declaration: " ^ name)
        else
            updateEnv(name, INT, m0)
    end
  | typeCheck( itree(inode("declaration", _), [ itree(inode("bool", _), []), id1, itree(inode(";", _), []) ]), m0 ) =
    let
        val name = leafText id1
    in
        if isDeclared(name, m0) then
            raise Fail("Duplicate declaration: " ^ name)
        else
            updateEnv(name, BOOL, m0)
    end

(* <assignment> ::= assign id = <expression> ; *)
  | typeCheck( itree(inode("assignment", _), [ itree(inode("assign", _), []), id1, itree(inode("=", _), []), expr1, itree(inode(";", _), []) ]), m0 ) =
    let
        val name = leafText id1
        val t1 = getType(name, m0)
        val t2 = typeOf(expr1, m0)
    in
        if t1 <> ERROR andalso t1 = t2 then
            m0
        else
            raise Fail("Type error in assignment to " ^ name)
    end

(* <printStmt> ::= print <expression> ; *)
  | typeCheck( itree(inode("printStmt", _), [ itree(inode("print", _), []), expr1, itree(inode(";", _), []) ]), m0 ) =
    let
        val t = typeOf(expr1, m0)
    in
        if t = INT orelse t = BOOL then
            m0
        else
            raise Fail("Type error in print statement")
    end

(* <block> ::= { <stmtList> } *)
  | typeCheck( itree(inode("block", _), [ itree(inode("{", _), []), stmtList1, itree(inode("}", _), []) ]), m0 as (outerEnv, _, _) ) =
    let
        val mInner = typeCheck(stmtList1, m0)
    in
        restoreEnv(outerEnv, mInner)
    end

(* <ifStmt> ::= if (<expression>) <block> | if (<expression>) <block> else <block> *)
  | typeCheck( itree(inode("ifStmt", _), [ itree(inode("if", _), []), itree(inode("(", _), []), expr1, itree(inode(")", _), []), block1 ]), m0 ) =
    let
        val condType = typeOf(expr1, m0)
        val _ = typeCheck(block1, m0)
    in
        if condType = BOOL then
            m0
        else
            raise Fail("Type error in if condition")
    end
  | typeCheck( itree(inode("ifStmt", _), [ itree(inode("if", _), []), itree(inode("(", _), []), expr1, itree(inode(")", _), []), block1, itree(inode("else", _), []), block2 ]), m0 ) =
    let
        val condType = typeOf(expr1, m0)
        val _ = typeCheck(block1, m0)
        val _ = typeCheck(block2, m0)
    in
        if condType = BOOL then
            m0
        else
            raise Fail("Type error in if-else condition")
    end

(* <whileStmt> ::= while (<expression>) <block> *)
  | typeCheck( itree(inode("whileStmt", _), [ itree(inode("while", _), []), itree(inode("(", _), []), expr1, itree(inode(")", _), []), block1 ]), m0 ) =
    let
        val condType = typeOf(expr1, m0)
        val _ = typeCheck(block1, m0)
    in
        if condType = BOOL then
            m0
        else
            raise Fail("Type error in while condition")
    end

(* <incDecStmt> ::= <decoratedId> ; *)
  | typeCheck( itree(inode("incDecStmt", _), [ decoratedId1, itree(inode(";", _), []) ]), m0 ) =
    if typeOf(decoratedId1, m0) = INT then
        m0
    else
        raise Fail("Type error in increment/decrement statement")

(* <forStmt> ::= for (<assignment> <expression>; <decoratedId>) <block> *)
  | typeCheck( itree(inode("forStmt", _), [ itree(inode("for", _), []), itree(inode("(", _), []), assign1, expr1, itree(inode(";", _), []), decId1, itree(inode(")", _), []), block1 ]), m0 ) =
    let
        val m1 = typeCheck(assign1, m0)
        val condType = typeOf(expr1, m1)
        val decType = typeOf(decId1, m1)
        val _ = typeCheck(block1, m1)
    in
        if condType = BOOL andalso decType = INT then
            m1
        else
            raise Fail("Type error in for loop")
    end

  | typeCheck( itree(inode(x_root, _), _), _ ) =
    raise Fail("\n\nIn typeCheck root = " ^ x_root ^ "\n\n")
  | typeCheck _ =
    raise Fail("Error in TypeChecker.typeCheck - this should never occur")

(* ============================================================================ *)
end (* struct *)
(* ============================================================================ *)