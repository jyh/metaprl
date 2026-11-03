(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 section 4, plan group C: the substitution
 * lemma's foundations.
 *
 * A binder's type annotation is an ordinary child term here, so a variable may sit
 * in a type position, and then substituting a token or a value for it changes the
 * checker's result.  OBJECT-L1 section 2's grammar has no variables in types
 * (tau ::= beta | tau1 -> tau2); tyok states that as a check on the syntax: every type
 * position holds a type term (int, bool, arrows of type terms; no variable), and
 * every child is tyok.
 *)
extends Virl1_atom

open Basic_tactics

(* A type term: int, bool, or an arrow of type terms.  No variable. *)
define unfold_is_tyterm : is_tyterm{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; int_op}; btrue;
      ifthenelse{is_same_op{'o; bool_op}; btrue;
      ifthenelse{is_same_op{'o; arrow_op}; band{'q hd{'s}; 'q hd{tl{'s}}};
      bfalse}}}}}} 't

(* An operator node: not a variable, and not a token (a prim's operator position: tc reads that
   child's operator).  A token is excluded so that a token and a variable look the same to tyok:
   then tyok of a body follows from tyok of its token instance (virl1_ktyok). *)
define unfold_is_node : is_node{'t} <--> dest_bterm{'t; l, r. bfalse; d, o, s. bnot{is_same_op{'o; tvar_op}}}

(* The type positions of a node hold type terms (lam: 0; fix: 0, 1; let: 0; a token's type: 0),
   and a prim's operator position holds a node. 
   The token is not in L1's grammar, but the induction of plan group C runs over raw terms, and
   tc gives a token its child as its type, so a variable there would change tc's result; a
   variable in the prim's operator position would give the token's operator on one side and a
   value's on the other. *)
define unfold_typos : typos{'o; 's} <-->
   ifthenelse{is_same_op{'o; lam_op}; is_tyterm{hd{'s}};
   ifthenelse{is_same_op{'o; fix_op}; band{is_tyterm{hd{'s}}; is_tyterm{hd{tl{'s}}}};
   ifthenelse{is_same_op{'o; let_op}; is_tyterm{hd{'s}};
   ifthenelse{is_same_op{'o; tvar_op}; is_tyterm{hd{'s}};
   ifthenelse{is_same_op{'o; prim_op}; is_node{hd{'s}};
   btrue}}}}}

(* Every type position in the term holds a type term.  The check reaches a node's first three
   children (guarded by the list's length): no operator that tc recurses into has more (let,
   if and fix have three).  A fourth child (eff's body) is not checked, and tc gives inr on eff. *)
define unfold_tyok : tyok{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. btrue; d, o, s.
      band{typos{'o; 's};
      band{ifthenelse{lt_bool{0; length{'s}}; 'q hd{'s}; btrue};
      band{ifthenelse{lt_bool{1; length{'s}}; 'q hd{tl{'s}}; btrue};
           ifthenelse{lt_bool{2; length{'s}}; 'q hd{tl{tl{'s}}}; btrue}}}}}}} 't

(* One equation per form. *)
interactive_rw is_tyterm_var :
   ('l in nat) --> ('r in nat) -->
   is_tyterm{var{'l; 'r}} <--> bfalse

interactive_rw is_tyterm_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   is_tyterm{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; int_op}; btrue;
      ifthenelse{is_same_op{'op; bool_op}; btrue;
      ifthenelse{is_same_op{'op; arrow_op}; band{is_tyterm{hd{'st}}; is_tyterm{hd{tl{'st}}}};
      bfalse}}}

interactive_rw tyok_var :
   ('l in nat) --> ('r in nat) -->
   tyok{var{'l; 'r}} <--> btrue

interactive_rw tyok_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   tyok{mk_bterm{'d; 'op; 'st}} <-->
      band{typos{'op; 'st};
      band{ifthenelse{lt_bool{0; length{'st}}; tyok{hd{'st}}; btrue};
      band{ifthenelse{lt_bool{1; length{'st}}; tyok{hd{tl{'st}}}; btrue};
           ifthenelse{lt_bool{2; length{'st}}; tyok{hd{tl{tl{'st}}}}; btrue}}}}

(* Both are booleans on every term (by induction in the _aux forms, which carry no intro tag,
   so autoT cannot borrow the rule inside its own proof). *)
interactive is_tyterm_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm{'t} in bool }

interactive is_tyterm_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm{'t} in bool }

interactive is_node_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_node{'t} in bool }

interactive is_node_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_node{'t} in bool }

interactive typos_wf 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- typos{'op; 'st} in bool }

interactive tyok_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyok{'t} in bool }

interactive tyok_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyok{'t} in bool }

(* Lists of a known length, written out. *)
interactive len0_nil :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 0 in int } -->
   sequent { <H> >- 'l ~ nil }

interactive len2_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 2 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; cons{hd{tl{'l}}; nil}} }

(* A type term's instance does not depend on what is substituted for its outer binders. *)
interactive tyterm_substl :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 's1 in list } -->
   [wf] sequent { <H> >- 's2 in list } -->
   sequent { <H> >- is_tyterm{'c} = btrue in bool } -->
   sequent { <H> >- length{'s1} = bdepth{'c} in int } -->
   sequent { <H> >- length{'s2} = bdepth{'c} in int } -->
   sequent { <H> >- substl{'c; 's1} ~ substl{'c; 's2} }

(* ty_eq's equations on nodes. *)
interactive_rw ty_eq_mk_var :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   ('l in nat) --> ('r in nat) -->
   ty_eq{mk_bterm{'d; 'op; 'st}; var{'l; 'r}} <--> bfalse

interactive_rw ty_eq_mk_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   ('d2 in nat) --> ('op2 in Operator) --> ('st2 in list{BTerm}) --> compatible_shapes{'d2; shape{'op2}; 'st2} -->
   ty_eq{mk_bterm{'d; 'op; 'st}; mk_bterm{'d2; 'op2; 'st2}} <-->
      ifthenelse{is_same_op{'op; int_op}; is_same_op{'op2; int_op};
      ifthenelse{is_same_op{'op; bool_op}; is_same_op{'op2; bool_op};
      ifthenelse{is_same_op{'op; arrow_op};
         band{is_same_op{'op2; arrow_op}; band{ty_eq{hd{'st}; hd{'st2}}; ty_eq{hd{tl{'st}}; hd{tl{'st2}}}}};
      bfalse}}}

(* ty_eq is sound on closed type terms. *)
interactive ty_eq_sound :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- is_tyterm{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq{'a; 'b} = btrue in bool } -->
   sequent { <H> >- 'a = 'b in BTerm{0} }
