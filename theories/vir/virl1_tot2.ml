(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 sections 4-5 foundation, part 2:
 * substitution of a CLOSED term is well-formed and lowers the depth by one.
 * l1step and tc substitute a value or a typed token into a binder body, so
 * their totality rests on this.  The substituted term must have depth 0:
 * subst{var{0; r}; t} = bind{r; t}, whose depth is r + bdepth{t}.
 *)
extends Virl1_tot

open Basic_tactics

interactive bterm2_intro :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- bdepth{'e} = 'n in nat } -->
   sequent { <H> >- 'e in BTerm{'n} }

interactive bindn_closed_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bind{'n; 't} in BTerm{'n} }

(* The list facts are proved by index, never by list induction: an induction would move the
   membership hypothesis into the goal, and re-introducing it asks for its typehood, which is
   the membership itself (equalityType needs a in T). *)
interactive shapes_length 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- length{'sh} = length{'st} in int }

interactive shapes_index :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   [wf] sequent { <H> >- 'i in Index{'sh} } -->
   sequent { <H> >- 'd +@ nth{'sh; 'i} = bdepth{nth{'st; 'i}} in int }

interactive subst_nth_wf 'd 'sh :
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- 'd >= 1 } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- all_list{'st; s. bdepth{'s} >= 1 => subst{'s; 't} in BTerm{bdepth{'s} -@ 1}} } -->
   [wf] sequent { <H> >- 'i in Index{'st} } -->
   sequent { <H> >- subst{nth{'st; 'i}; 't} in BTerm{bdepth{nth{'st; 'i}} -@ 1} }

interactive subst_list_wf 'd 'sh :
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- 'd >= 1 } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- all_list{'st; s. bdepth{'s} >= 1 => subst{'s; 't} in BTerm{bdepth{'s} -@ 1}} } -->
   sequent { <H> >- subst_list{'st; 't} in list{BTerm} }

interactive subst_list_compat :
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- 'd >= 1 } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- all_list{'st; s. bdepth{'s} >= 1 => subst{'s; 't} in BTerm{bdepth{'s} -@ 1}} } -->
   sequent { <H> >- compatible_shapes{'d -@ 1; 'sh; subst_list{'st; 't}} }

interactive subst_list_shapes :
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- 'd >= 1 } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   sequent { <H> >- compatible_shapes{'d; 'sh; 'st} } -->
   sequent { <H> >- all_list{'st; s. bdepth{'s} >= 1 => subst{'s; 't} in BTerm{bdepth{'s} -@ 1}} } -->
   sequent { <H> >- subst_list{'st; 't} in list{BTerm} & compatible_shapes{'d -@ 1; 'sh; subst_list{'st; 't}} }

interactive subst_wf :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} >= 1 } -->
   sequent { <H> >- subst{'e; 't} in BTerm{bdepth{'e} -@ 1} }
