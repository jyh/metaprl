(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 5, LOCAL UNCOUNTED DRAFT.  Type soundness of the runtime
 * checker tc2r over l2step: the token-replacement lemma on runtime terms (names renamed injectively,
 * type tokens replaced by name-free values, literal names fixed), the invariant inv2, preservation,
 * progress, and Y5.
 *)
extends Virl2_semr

open Basic_tactics

(* Atom mode never reads the live-name list: every atom case passes nil (lam, fix) or no list at all. *)
interactive tc2r_atom_dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; 't} ~ tc2r{bfalse; 'n; nil; 't} }

(* No variable occurs in t (a literal's kid under binders is var-free, so substitution leaves it alone). *)
define unfold_nvar : nvar{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. bfalse; d, op, st.
      list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}} 't

interactive nvar_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nvar{'t} in bool }

interactive nvar_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nvar{'t} in bool }

(* rho fixes every LITERAL name of t (a cvar/capv node with a var-free numeral kid), and t has no literal type token.
   It replaces renP's nlt: runtime terms carry capv literals, the names of regions allocated earlier. *)
define unfold_litfix : litfix{'rho; 't} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; tvar_op}; bfalse;
      ifthenelse{bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}};
         list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{'rho vdec{'h}; vdec{'h}}; bfalse}};
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}}} 't

interactive litfix_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- litfix{'rho; 't} in bool }

interactive litfix_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- litfix{'rho; 't} in bool }
