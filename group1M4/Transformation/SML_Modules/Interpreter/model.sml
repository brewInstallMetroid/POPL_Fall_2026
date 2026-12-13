(* =========================================================================================================== *)
structure Model =

struct

(* =========================================================================================================== *)
(* This function may be useful to get the leaf node of a tree -- which is always a string (even for integers).
   It is up to the interpreter to translate values accordingly (e.g., string to integer and string to boolean).
   
   Consult (i.e., open Int and open Bool) the SML structures Int and Bool for functions that can help with 
   this translation. 
*)
fun getLeaf( term ) = CONCRETE.leavesToStringRaw term


(* For your typeChecker you may want to have a datatype that defines the types 
  (i.e., integer, boolean and error) in your language. *)
datatype types = INT | BOOL | ERROR;


(* It is recommended that your model store integers and Booleans in an internal form (i.e., as terms belonging to
   a userdefined datatype (e.g., denotable_value). If this is done, the store can be modeled as a list of such values.
*)
datatype denotable_value = Boolean of bool
                          | Integer of int;


type loc   = int
type env   = (string * types * loc) list
type store = (loc * denotable_value) list


(* The model defined here is a triple consisting of an environment, an address counter, and a store. The environment
   and the store are lists similar to what we have used in class. The address counter serves as an implementation of
   new(). Note that, depending on your implementation, this counter either contains the address of (1) the
   next available memory location, or (2) the last used memory location -- it all depends on when the counter is 
   incremented. *)
val initialModel = ( []:env, 0:loc, []:store )

(* =========================================================================================================== *)
(* Helper Functions for Type Checking and Semantics                                                            *)
(* =========================================================================================================== *)

(* Look up the most recent binding (types * loc) for an identifier in the environment *)
fun lookupEnv (name : string, (env : env, _, _)) : (types * loc) option =
    let
        fun find [] = NONE
          | find ((id, t, l) :: rest) =
            if id = name then SOME (t, l) else find rest
    in
        find env
    end

(* Return true if identifier is already bound in the current environment *)
fun isDeclared (name : string, m) : bool =
    Option.isSome (lookupEnv (name, m))

(* Return the static type of an identifier, or ERROR if undeclared *)
fun getType (name : string, m) : types =
    case lookupEnv (name, m) of
        SOME (t, _) => t
      | NONE => ERROR

(* Return the store location of a declared identifier *)
fun getLoc (name : string, m) : loc =
    case lookupEnv (name, m) of
        SOME (_, l) => l
      | NONE => raise Fail ("Undeclared identifier: " ^ name)

(* Allocate a fresh address and bind (name, t, newLoc) in the environment *)
fun updateEnv (name : string, t : types, (env, nextLoc, s)) =
    let
        val newLoc = nextLoc
    in
        ((name, t, newLoc) :: env, nextLoc + 1, s)
    end

(* Read the denotable_value stored at targetLoc *)
fun accessStore (targetLoc : loc, (_, _, s : store)) : denotable_value =
    let
        fun find [] = raise Fail ("Unallocated store location: " ^ Int.toString targetLoc)
          | find ((l, v) :: rest) =
            if l = targetLoc then v else find rest
    in
        find s
    end

(* Write or update valNew at targetLoc while preserving env and nextLoc *)
fun updateStore (targetLoc : loc, valNew : denotable_value, (env, nextLoc, s : store)) =
    let
        fun upsert [] = [(targetLoc, valNew)]
          | upsert ((l, v) :: rest) =
            if l = targetLoc then (targetLoc, valNew) :: rest
            else (l, v) :: upsert rest
    in
        (env, nextLoc, upsert s)
    end

(* Restore outer environment upon leaving a block while keeping updated address counter and store *)
fun restoreEnv (outerEnv : env, (_, nextLoc, s)) =
    (outerEnv, nextLoc, s)

(* =========================================================================================================== *)
end; (* struct *)
(* =========================================================================================================== *)