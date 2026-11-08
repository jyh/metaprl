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

(* A name-free term: no literal name anywhere (values substituted for type tokens carry no region). *)
define unfold_nmf : nmf{'v} <--> (all k: int. occ2{'k; 'v} = bfalse in bool)

interactive nmf_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nmf{'v} Type }

(* The top operator is not an argument-list constructor: rRest, rArg and argl all read inr on such a term. *)
define unfold_nlc : nlc{'v} <-->
   dest_bterm{'v; l, r. btrue; d, op, st. bnot{bor{is_same_op{'op; nil_op}; is_same_op{'op; cons_op}}}}

interactive nlc_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} in bool }

(* s replaces the tokens of tau: a type token by a name-free ATOM typed (atom mode, any counter) at the token's
   type; a name token (cvar or capv) by a name token of either kind whose name is rho of the old one. *)
define unfold_agree2 : agree2{'rho; 's; 'tau} <-->
   ((length{'s} = length{'tau} in int) &
    all i: nat. ('i < length{'tau} =>
      decide{nth{'tau; 'i};
         ty. ((all n: int. tc2r{bfalse; 'n; nil; nth{'s; 'i}} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; nth{'s; 'i}} = inr{it} in BTerm{0} + unit) &
               ((nlc{nth{'s; 'i}} = btrue in bool) & (nmf{nth{'s; 'i}} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. ((nth{'s; 'i} = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))}))

interactive agree2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} Type }

(* rsubP, the token-replacement motive on runtime terms: renP with tau2's tokens generalised to s (agree2) and
   nlt generalised to litfix. *)
define unfold_rsubP : rsubP{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all s: list{BTerm{0}}. all n: int. all n2: int.
   all dl: list{int}. all m: bool. (length{'tau} = bdepth{'t} in int => (agree2{'rho; 's; 'tau} =>
      (litfix{'rho; 't} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; 'dl; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
         tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; substl{'t; 's}} ~
         tc2r{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}})))))

define unfold_rsubRest : rsubRest{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all s: list{BTerm{0}}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (agree2{'rho; 's; 'tau} =>
      (litfix{'rho; 't} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all p: Operator. all t1: BTerm{0}.
         rRest{substl{'t; 's}; 'p; 't1; 'n2} ~ rRest{substl{'t; map{y. tok2{'y}; 'tau}}; 'p; 't1; 'n})))))

define unfold_rsubArg : rsubArg{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all s: list{BTerm{0}}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (agree2{'rho; 's; 'tau} =>
      (litfix{'rho; 't} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all p: Operator.
         rArg{substl{'t; 's}; 'p; 'n2} ~ rArg{substl{'t; map{y. tok2{'y}; 'tau}}; 'p; 'n})))))

define unfold_rsubEffa : rsubEffa{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all s: list{BTerm{0}}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (agree2{'rho; 's; 'tau} =>
      (litfix{'rho; 't} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all k: nat.
         rEffa{substl{'t; 's}; 'n2; 'k} ~ rEffa{substl{'t; map{y. tok2{'y}; 'tau}}; 'n; 'k})))))

define unfold_rsubAl : rsubAl{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all s: list{BTerm{0}}.
   (length{'tau} = bdepth{'t} in int => (agree2{'rho; 's; 'tau} =>
      alen{substl{'t; 's}} = alen{substl{'t; map{y. tok2{'y}; 'tau}}} in int))

(* rsubP's variable case: a replacement related to its token by agree2 is checked like the token. *)
interactive rsub_tok 'rho :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- tc2r{'m; 'n2; 'dl2; 'v} ~ tc2r{'m; 'n; 'dl; tok2{'y}} }

interactive rsubP_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubP{'rho; var{'l; 'r}} }

(* On an nlc term the three companions' readers give inr and the argument-list length is 0. *)
interactive nlc_rRest :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- rRest{'v; 'p; 't1; 'n} ~ inr{it} }

interactive nlc_rArg :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- rArg{'v; 'p; 'n} ~ inr{it} }

interactive nlc_argl :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{'v} ~ inr{it} }

interactive nlc_rEffa :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- rEffa{'v; 'n; 'k} ~ inr{it} }

interactive nlc_alen :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- alen{'v} ~ 0 }

(* Every replacement agree2 allows is nlc: a value by agree2's own clause, a name token by its op. *)
interactive agr_nlc 'rho 'y :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- nlc{'v} = btrue in bool }

interactive rsubRest_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubRest{'rho; var{'l; 'r}} }

interactive rsubArg_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubArg{'rho; var{'l; 'r}} }

interactive rsubEffa_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubEffa{'rho; var{'l; 'r}} }

interactive rsubAl_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- rsubAl{'rho; var{'l; 'r}} }

(* litfix descends: at a node that is neither a type token nor a name, every kid has litfix. *)
interactive litfix_kids_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. litfix{'rho; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{litfix{'rho; 'c}}}) }

interactive litfix_kids :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. litfix{'rho; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{litfix{'rho; 'c}}} }

interactive litfix_kid 'd 'op :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- litfix{'rho; nth{'st; 'i}} = btrue in bool }

(* A binder's token pair related by tokR meets agree2's clause, the replacement being the new token itself. *)
interactive agr_tokR 'y2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; tok2{'y2}} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; tok2{'y2}} = inr{it} in BTerm{0} + unit) &
               ((nlc{tok2{'y2}} = btrue in bool) & (nmf{tok2{'y2}} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. ((tok2{'y2} = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} }

(* A binder extends both lists by one clause-related pair (agr_tokR's form). *)
interactive agree2_snoc :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- agree2{'rho; append{'s; cons{'v; nil}}; append{'tau; cons{'y; nil}}} }

(* nvar descends: every kid of a var-free node is var-free (nlt_kids' shape, no operator test). *)
interactive nvar_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. nvar{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{nvar{'c}}}) }

interactive nvar_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. nvar{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{nvar{'c}}} }

interactive nvar_kid 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nvar{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- nvar{nth{'st; 'i}} = btrue in bool }

(* A var-free term's numeral readers do not see a substitution (a literal's kid is read the same under substl). *)
interactive is_num_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all t: BTerm. (length{'s} <= bdepth{'t} => (nvar{'t} = btrue in bool =>
      is_num{substl{'t; 's}} = is_num{'t} in bool)) }

interactive is_num_substl :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- length{'s} <= bdepth{'t} } -->
   sequent { <H> >- nvar{'t} = btrue in bool } -->
   sequent { <H> >- is_num{substl{'t; 's}} ~ is_num{'t} }

interactive vdec_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all t: BTerm. (length{'s} <= bdepth{'t} => (nvar{'t} = btrue in bool =>
      vdec{substl{'t; 's}} = vdec{'t} in int)) }

interactive vdec_substl :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- length{'s} <= bdepth{'t} } -->
   sequent { <H> >- nvar{'t} = btrue in bool } -->
   sequent { <H> >- vdec{substl{'t; 's}} ~ vdec{'t} }

(* The rsub motive at a binder-free kid of a node that is no name, from the node's own hypotheses (renP_kid0's form). *)
interactive rsubP_kid0 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; substl{nth{'st; 'i}; 's}} ~
      tc2r{'m; 'n; 'dl; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} }

(* rsubRest's motive at a binder-free kid of a node that is no name (rsubP_kid0 with dl = nil). *)
interactive rsubRest_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubRest{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rRest{substl{nth{'st; 'i}; 's}; 'p; 't1; 'n2} ~
      rRest{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'p; 't1; 'n} }


(* rsubEffa's motive at a binder-free kid of a node that is no name (renEffa_kid0's form). *)
interactive rsubEffa_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubEffa{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rEffa{substl{nth{'st; 'i}; 's}; 'n2; 'k} ~
      rEffa{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'n; 'k} }

(* rsubArg's motive at a binder-free kid of a node that is no name (renArg_kid0's form). *)
interactive rsubArg_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubArg{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rArg{substl{nth{'st; 'i}; 's}; 'p; 'n2} ~
      rArg{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'p; 'n} }

(* rsubAl's motive at a binder-free kid (renAl_kid0's form). *)
interactive rsubAl_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubAl{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- alen{substl{nth{'st; 'i}; 's}} = alen{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} in int }

(* The rsub motive at a kid under ONE binder of a node that is no name: the binder's token is y on the source side and its
   tokR partner y2 on the replaced side (agree2_snoc with agr_tokR). renP_kid1's form. *)
interactive rsubP_kid1 'd 'op 'st 'y 'y2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl; 'n +@ 1} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2 +@ 1; map{x. 'rho 'x; 'dl}; subst{substl{nth{'st; 'i}; 's}; tok2{'y2}}} ~
      tc2r{'m; 'n +@ 1; 'dl; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

(* rsubP_kid1 with the counters unchanged (a type binder), and the two-binder form (renP_kid1z / renP_kid2z's). *)
interactive rsubP_kid1z 'd 'op 'st 'y 'y2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; subst{substl{nth{'st; 'i}; 's}; tok2{'y2}}} ~
      tc2r{'m; 'n; 'dl; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

interactive rsubP_kid2z 'd 'op 'st 'y1 'y2 'z1 'z2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'z1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'z2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 2 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- tokR{'rho; 'y1; 'z1} } -->
   sequent { <H> >- tokR{'rho; 'y2; 'z2} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; subst{subst{substl{nth{'st; 'i}; 's}; tok2{'z1}}; tok2{'z2}}} ~
      tc2r{'m; 'n; 'dl; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} }

(* The node case of the prim branch's tail body, across the token replacement (renRest_mk's form). *)
interactive rsubRest_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- rsubRest{'rho; mk_bterm{'d; 'op; 'st}} }

(* The node case of the prim branch's argument body, across the token replacement (renArg_mk's form). *)
interactive rsubArg_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubRest{'rho; 'c}} } -->
   sequent { <H> >- rsubArg{'rho; mk_bterm{'d; 'op; 'st}} }

(* The node case of eff's argument reader, across the token replacement (renEffa_mk's form). *)
interactive rsubEffa_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubEffa{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubAl{'rho; 'c}} } -->
   sequent { <H> >- rsubEffa{'rho; mk_bterm{'d; 'op; 'st}} }

(* The node case of the argument-list length, across the token replacement (renAl_mk's form). *)
interactive rsubAl_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubAl{'rho; 'c}} } -->
   sequent { <H> >- rsubAl{'rho; mk_bterm{'d; 'op; 'st}} }

(* occRs's variable case: one token, its replacement related by agree2's clause, read at a name injective against
   the token's name. A type token reads no name on either side (nmf / nlt); a name token reads rho of its name. *)
interactive occRs_tok :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- all b: int. ("assert"{occ2{'b; tok2{'y}}} => ('rho 'b = 'rho 'a in int => 'b = 'a in int)) } -->
   sequent { <H> >- occ2{'rho 'a; 'v} = occ2{'a; tok2{'y}} in bool }

(* occRs's literal node (cvar/capv): its numeral kid is var-free, so both instances read the same name p = vdec, and
   rho fixes p (litfix); p = rho a forces p = a by the injectivity hypothesis at b = p. *)
interactive occRs_lit :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all_list{'st; c. length{'tau} <= bdepth{'c}} } -->
   sequent { <H> >- "assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{'rho vdec{'h}; vdec{'h}}; bfalse}}} } -->
   sequent { <H> >- all b: int. ("assert"{list_ind{map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'b}; bfalse}}} =>
      ('rho 'b = 'rho 'a in int => 'b = 'a in int)) } -->
   sequent { <H> >- list_ind{map{y. substl{'y; 's}; 'st}; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'rho 'a}; bfalse}} =
      list_ind{map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'a}; bfalse}} in bool }

(* occ2 across the token replacement, at a name injective against the instance's names (occS_kids/occS_aux's forms;
   litfix in place of nlt, so a literal cvar/capv node reads a name rho fixes). *)
interactive occRs_kids :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'tau} <= bdepth{'c} => ("assert"{litfix{'rho; 'c}} =>
         ((all b: int. ("assert"{occ2{'b; substl{'c; map{y. tok2{'y}; 'tau}}}} => ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
         occ2{'rho 'a; substl{'c; 's}} = occ2{'a; substl{'c; map{y. tok2{'y}; 'tau}}} in bool)))} =>
      (all_list{'st; c. "assert"{litfix{'rho; 'c}}} =>
      ((all b: int. ("assert"{list_ind{map{x. occ2{'b; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}}; bfalse; h, tl, r. bor{'h; 'r}}} =>
         ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
      map{x. occ2{'rho 'a; 'x}; map{y. substl{'y; 's}; 'st}} =
         map{x. occ2{'a; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool}))))) }

interactive occRs_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- all x: BTerm. (length{'tau} <= bdepth{'x} => ("assert"{litfix{'rho; 'x}} =>
      ((all b: int. ("assert"{occ2{'b; substl{'x; map{y. tok2{'y}; 'tau}}}} => ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
      occ2{'rho 'a; substl{'x; 's}} = occ2{'a; substl{'x; map{y. tok2{'y}; 'tau}}} in bool))) }

(* cn2 names a name the term carries: a capability name read by cn2 occurs (no nlt needed: cn2 and occ2 read the same
   first numeral kid of a cvar/capv node). *)
interactive cn2_occ2g :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- cn2{'t} = inl{'k} in int + unit } -->
   sequent { <H> >- "assert"{occ2{'k; 't}} }

(* A name-free value reads no capability name. *)
interactive cn2_nmf :
   [wf] sequent { <H> >- 'v in BTerm } -->
   sequent { <H> >- nmf{'v} } -->
   sequent { <H> >- cn2{'v} ~ inr{it} }

(* cn2's variable case across the token replacement: a type token reads no name on either side (nmf / nmo), a name
   token reads rho of its name (agree2's nmo equation). *)
interactive cn2s_tok :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- cn2{'v} = omap{'rho; cn2{tok2{'y}}} in int + unit }

(* cn2's literal case: a cvar/capv node whose first kid is a var-free numeral fixed by rho reads that numeral on both
   sides of the token replacement. *)
interactive cn2s_lit :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'e in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all_list{'st; c. length{'tau} <= bdepth{'c}} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = btrue in bool } -->
   sequent { <H> >- "assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{'rho vdec{'h}; vdec{'h}}; bfalse}}} } -->
   sequent { <H> >- compatible_shapes{'e; shape{'op}; map{y. substl{'y; 's}; 'st}} } -->
   sequent { <H> >- compatible_shapes{'e; shape{'op}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}} } -->
   sequent { <H> >- map{y. substl{'y; 's}; 'st} in list{BTerm} } -->
   sequent { <H> >- map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st} in list{BTerm} } -->
   sequent { <H> >- cn2{mk_bterm{'e; 'op; map{y. substl{'y; 's}; 'st}}} =
      omap{'rho; cn2{mk_bterm{'e; 'op; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}}}} in int + unit }

(* cn2_ren's rsub form: kid 0's capability name moves by rho across the token replacement (litfix replaces nlt). *)
interactive cn2_rsub 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; nth{'st; 0}} = btrue in bool } -->
   sequent { <H> >- cn2{substl{nth{'st; 0}; 's}} ~ omap{'rho; cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}}} }

(* occ2_kid_inst with the node's not-a-name fact given directly (litfix, unlike nlt, does not carry it). *)
interactive occ2_kid_instb 'd 'op 'st 'i :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- "assert"{occ2{'k; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{occ2{'k; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}}} }

(* occ_ren0's rsub form: a live name occurs in a binder-free kid's instance by s at rho a exactly when it occurs in the source
   instance (rho injective on the node's name set); the node is no name, so its kid carries litfix. *)
interactive occ_rs0 'd 'op 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} =>
      occ2{'rho 'a; substl{nth{'st; 'i}; 's}} = occ2{'a; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} in bool) }

(* cnhd_ren's rsub form: eff's name read (the head argument of kid 2's list) moves by rho across the token replacement. *)
interactive cnhd_rsub 'd 'op 'st 'tau 's :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'xs2 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; nth{'st; 2}} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; 's}} ~ inl{'xs2} } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}} ~ inl{'xs} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- cn2{hd{'xs2}} ~ omap{'rho; cn2{hd{'xs}}} }

(* eff's name read occurs in kid 2's instance (for injS); cnhd_rsub's premises, so the two share one skeleton. *)
interactive cnhd_occ2s 'd 'op 'st 'rho 's 'xs2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'xs2 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; nth{'st; 2}} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; 's}} ~ inl{'xs2} } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}} ~ inl{'xs} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      "assert"{occ2{'k; substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}}}) }

(* renP_let1's rsub form: let's bound kid (kid 1, binder-free) across the token replacement, checked at n + 1 under lfilt2{kid; dl}. *)
interactive rsubP_let1 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; lfilt2{substl{nth{'st; 1}; 's}; map{x. 'rho 'x; 'dl}}; substl{nth{'st; 1}; 's}} ~
      tc2r{btrue; 'n +@ 1; lfilt2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl}; substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}} }

(* occ2 at a literal cvar/capv node reads only the numeral kid, a var-free numeral, which a substitution leaves alone. *)
interactive occ2_lit_sub 'rho 'k :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'k in nat } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- length{'s} <= 'k } -->
   sequent { <H> >- all_list{'st; c. 'k <= bdepth{'c}} } -->
   sequent { <H> >- "assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{'rho vdec{'h}; vdec{'h}}; bfalse}}} } -->
   sequent { <H> >- list_ind{map{y. substl{'y; 's}; 'st}; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'a}; bfalse}} =
      list_ind{'st; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'a}; bfalse}} in bool }

(* occ2_snoc_kids / occ2_snoc_aux with litfix in nlt's place (a literal node reads the same numeral on both sides);
   rho's premise is LAST so the nlt proofs' hyp numbers stand. *)
interactive occ2_snoc_lf_kids :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. ((length{'tau} +@ 1) <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. ((length{'tau} +@ 1) <= bdepth{'c} => ("assert"{litfix{'rho; 'c}} =>
         occ2{'a; substl{'c; map{z. tok2{'z}; append{'tau; 'y :: nil}}}} = occ2{'a; substl{'c; map{z. tok2{'z}; 'tau}}} in bool))} =>
      (all_list{'st; c. "assert"{litfix{'rho; 'c}}} =>
      map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; append{'tau; 'y :: nil}}}; 'st}} =
         map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool})))) }

interactive occ2_snoc_lf_aux :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- occ2{'a; tok2{'y}} = bfalse in bool } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all x: BTerm. ((length{'tau} +@ 1) <= bdepth{'x} => ("assert"{litfix{'rho; 'x}} =>
      occ2{'a; substl{'x; map{z. tok2{'z}; append{'tau; 'y :: nil}}}} = occ2{'a; substl{'x; map{z. tok2{'z}; 'tau}}} in bool)) }

(* injS_bind1 with litfix in nlt's place: the node is no name (bor = bfalse, nlt's slot), and its litfix (LAST, so hyp numbers
   stand) gives the kid's litfix for occ2_snoc_lf_aux. *)
interactive injS_bind1b 'd 'op 'st 'dl 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 1 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl2}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ('n2 <= 'a => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl2; 'n2} }

(* renP_letc's rsub form: let-cap's body (kid 2, one binder) across the token replacement. *)
interactive rsubP_letc 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 2} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{lfiltn2{substl{nth{'st; 1}; 's}; map{x. 'rho 'x; 'dl}}; 'n2 :: nil};
         subst{substl{nth{'st; 2}; 's}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl}; 'n :: nil};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* tyop_kids / tyop_substl_aux / tyop_substl with any closed list s in tau2's tokens: an instance that is all type operators reads
   no substituted variable, so the substitution's other list does not matter. *)
interactive tyopS_kids :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'tau} <= bdepth{'c} => ("assert"{tyop{substl{'c; map{y. tok2{'y}; 'tau}}}} =>
         substl{'c; 's} = substl{'c; map{y. tok2{'y}; 'tau}} in BTerm))} =>
      ("assert"{list_ind{map{x. tyop{'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}}; btrue; h, tl, r. band{'h; 'r}}} =>
      map{y. substl{'y; 's}; 'st} = map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st} in list{BTerm})))) }

interactive tyopS_substl_aux :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- all x: BTerm. (length{'tau} <= bdepth{'x} => ("assert"{tyop{substl{'x; map{y. tok2{'y}; 'tau}}}} =>
      substl{'x; 's} = substl{'x; map{y. tok2{'y}; 'tau}} in BTerm)) }

interactive tyopS_substl :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{tyop{substl{'x; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- substl{'x; 's} ~ substl{'x; map{y. tok2{'y}; 'tau}} }

(* renP_letn's rsub form: let-n's body (kid 2, one type binder) across the token replacement. *)
interactive rsubP_letn 'd 'op 'st 'T :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 2} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- ty_eq2{'T; substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; lfiltn2{substl{nth{'st; 1}; 's}; map{x. 'rho 'x; 'dl}};
         subst{substl{nth{'st; 2}; 's}; a_tvar{substl{nth{'st; 0}; 's}}}} ~
      tc2r{btrue; 'n +@ 1; lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}; a_tvar{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}}}} }

(* renP_effa's rsub form: alloc's body (kid 3, one binder) across the token replacement. *)
interactive rsubP_effa 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{map{x. 'rho 'x; 'dl}; 'n2 :: nil};
         subst{substl{nth{'st; 3}; 's}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* renP_effc's rsub form: the effect-call body (kid 3, one binder) across the token replacement. *)
interactive rsubP_effc 'd 'op 'st 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{map{x. 'rho 'x; 'dl2}; 'n2 :: nil};
         subst{substl{nth{'st; 3}; 's}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{'dl2; 'n :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* renP_efft's rsub form: the type-effect body (kid 3, one type binder Y) across the token replacement. *)
interactive rsubP_efft 'd 'op 'st 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'s} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   [wf] sequent { <H> >- 'Y in BTerm{0} } -->
   sequent { <H> >- tyop{'Y} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; map{x. 'rho 'x; 'dl2};
         subst{substl{nth{'st; 3}; 's}; a_tvar{'Y}}} ~
      tc2r{btrue; 'n +@ 1; 'dl2;
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_tvar{'Y}}} }

(* tyop_substl over ANY two replacement lists: when no element of u is a type term, a type-term instance at u reads no
   replaced variable, so it is the instance at w too (tyopS_substl's mirror, at u = s, needs it). *)
interactive substl_map_p_wf :
   [wf] sequent { <H> >- 'us in list{BTerm{0}} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'us} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} => map{y. substl{'y; 'us}; 'st} in list{BTerm})) }

interactive tyopG_kids :
   [wf] sequent { <H> >- 'us in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ws in list{BTerm{0}} } -->
   sequent { <H> >- length{'ws} = length{'us} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'us} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'us} <= bdepth{'c} => ("assert"{tyop{substl{'c; 'us}}} =>
         substl{'c; 'ws} = substl{'c; 'us} in BTerm))} =>
      ("assert"{list_ind{map{x. tyop{'x}; map{y. substl{'y; 'us}; 'st}}; btrue; h, tl, r. band{'h; 'r}}} =>
      map{y. substl{'y; 'ws}; 'st} = map{y. substl{'y; 'us}; 'st} in list{BTerm})))) }

interactive tyopG_aux :
   [wf] sequent { <H> >- 'us in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ws in list{BTerm{0}} } -->
   sequent { <H> >- length{'ws} = length{'us} in int } -->
   sequent { <H> >- all i: nat. ('i < length{'us} => tyop{nth{'us; 'i}} = bfalse in bool) } -->
   sequent { <H> >- all x: BTerm. (length{'us} <= bdepth{'x} => ("assert"{tyop{substl{'x; 'us}}} =>
      substl{'x; 'ws} = substl{'x; 'us} in BTerm)) }

interactive tyopG :
   [wf] sequent { <H> >- 'us in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'ws in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'ws} = length{'us} in int } -->
   sequent { <H> >- length{'us} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{tyop{substl{'x; 'us}}} } -->
   sequent { <H> >- all i: nat. ('i < length{'us} => tyop{nth{'us; 'i}} = bfalse in bool) } -->
   sequent { <H> >- substl{'x; 'ws} ~ substl{'x; 'us} }

(* ret_inj's rsub form: the read name of ret's kid 0 is injective against dl (cn2_occ2g, so no nlt; s, agree2 and
   the not-a-name fact sit in ret_inj's tau2, rtokR and nlt slots so the proof's hyp numbers stand). *)
interactive ret_injb 'd 'op 'st 's 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all k: int. (cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}} = inl{'k} in int + unit =>
      all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) }

(* A type term is no atom: tc2r's atom mode accepts none of the type operators (so no agree2 replacement is a type term). *)
interactive tyop_atm_aux :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- all v: BTerm. ("assert"{tyop{'v}} => tc2r{bfalse; 'n; 'dl; 'v} ~ inr{it}) }

(* No agree2 replacement is a type term: a type token's is an atom (tyop_atm_aux), a name token's a name token. *)
interactive agr_ntyop 'rho 'y :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- tyop{'v} = bfalse in bool }

interactive agr_ntyops 'rho 'tau :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- all i: nat. ('i < length{'s} => tyop{nth{'s; 'i}} = bfalse in bool) }

(* tyR_r / tyR_l / tyR_nc across the token replacement: a type-term instance reads no replaced variable on either side
   (tyopS_substl from tau, tyopG from s, whose elements are no type terms by agree2). *)
interactive tyRs_r 'rho :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- ty_eq2{'T; substl{'x; 's}} = ty_eq2{'T; substl{'x; map{y. tok2{'y}; 'tau}}} in bool }

interactive tyRs_l 'rho :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- ty_eq2{substl{'x; 's}; 'T} = ty_eq2{substl{'x; map{y. tok2{'y}; 'tau}}; 'T} in bool }

interactive tyRs_nc 'rho :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- no_cap{substl{'x; 's}} = no_cap{substl{'x; map{y. tok2{'y}; 'tau}}} in bool }

(* An agree2 replacement's head is no eff operator: an atom (tc2r's atom mode accepts none) or a name token. So a body G that
   ignores every non-eff operator reads one answer at it and at any token (rsubEff1's var case). *)
interactive tok_effG :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; alloc_op} = bfalse in bool => (is_same_op{'p; load_op} = bfalse in bool =>
      (is_same_op{'p; store_op} = bfalse in bool => (is_same_op{'p; free_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op])))) } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y2}; l, r. inr{it}; d1, p, st2. 'G['p]} }

interactive atm_effG 'ty 'n :
   [wf] sequent { <H> >- 'v in BTerm } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; alloc_op} = bfalse in bool => (is_same_op{'p; load_op} = bfalse in bool =>
      (is_same_op{'p; store_op} = bfalse in bool => (is_same_op{'p; free_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op])))) } -->
   sequent { <H> >- dest_bterm{'v; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y2}; l, r. inr{it}; d1, p, st2. 'G['p]} }

interactive agr_effG 'rho 'y :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; alloc_op} = bfalse in bool => (is_same_op{'p; load_op} = bfalse in bool =>
      (is_same_op{'p; store_op} = bfalse in bool => (is_same_op{'p; free_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op])))) } -->
   sequent { <H> >- dest_bterm{'v; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. 'G['p]} }

(* The eff branch's body ignores every non-eff operator (rsubEff1's last premise at that body). *)
interactive noeff_eff :
   sequent { <H> >- all p: Operator. (is_same_op{'p; alloc_op} = bfalse in bool => (is_same_op{'p; load_op} = bfalse in bool =>
      (is_same_op{'p; store_op} = bfalse in bool => (is_same_op{'p; free_op} = bfalse in bool =>
      decide{'K; xs. ifthenelse{is_same_op{'p; alloc_op}; 'A['xs]; ifthenelse{is_same_op{'p; load_op}; 'B['xs];
         ifthenelse{is_same_op{'p; store_op}; 'C['xs]; ifthenelse{is_same_op{'p; free_op}; 'D['xs]; inr{it}}}}}; x. inr{it}} ~
      decide{'K; xs. ifthenelse{is_same_op{tvar_op; alloc_op}; 'A['xs]; ifthenelse{is_same_op{tvar_op; load_op}; 'B['xs];
         ifthenelse{is_same_op{tvar_op; store_op}; 'C['xs]; ifthenelse{is_same_op{tvar_op; free_op}; 'D['xs]; inr{it}}}}}; x. inr{it}})))) }

(* eff_inj's rsub form (ret_injb's at kid 2): s, agree2 and the not-a-name fact sit in eff_inj's tau2, rtokR and nlt slots. *)
interactive eff_injb 'd 'op 'st 'tau 's 'n 'xs :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      "assert"{occ2{'k; substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}}}) } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) }

(* rsubEff1: eff's operator kid (kid 1, binder-free) read across the token replacement (renEff1's form). The two heads may
   differ (an atom against a tvar token), so G must ignore every non-eff operator; the eff branch's body does. *)
interactive rsubEff1 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; alloc_op} = bfalse in bool => (is_same_op{'p; load_op} = bfalse in bool =>
      (is_same_op{'p; store_op} = bfalse in bool => (is_same_op{'p; free_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op])))) } -->
   sequent { <H> >- dest_bterm{substl{nth{'st; 1}; 's}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~
      dest_bterm{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; l, r. inr{it}; d1, p, st2. 'G['p]} }

(* The prim analogues (kid 0, rArg's nine guards): r90p.py from the eff forms. *)
interactive tok_primG :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; add_op} = bfalse in bool => (is_same_op{'p; sub_op} = bfalse in bool => (is_same_op{'p; mul_op} = bfalse in bool => (is_same_op{'p; lt_op} = bfalse in bool => (is_same_op{'p; le_op} = bfalse in bool => (is_same_op{'p; eq_op} = bfalse in bool => (is_same_op{'p; and_op} = bfalse in bool => (is_same_op{'p; or_op} = bfalse in bool => (is_same_op{'p; not_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op]))))))))) } -->
   sequent { <H> >- dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y2}; l, r. inr{it}; d1, p, st2. 'G['p]} }

interactive atm_primG 'ty 'n :
   [wf] sequent { <H> >- 'v in BTerm } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; add_op} = bfalse in bool => (is_same_op{'p; sub_op} = bfalse in bool => (is_same_op{'p; mul_op} = bfalse in bool => (is_same_op{'p; lt_op} = bfalse in bool => (is_same_op{'p; le_op} = bfalse in bool => (is_same_op{'p; eq_op} = bfalse in bool => (is_same_op{'p; and_op} = bfalse in bool => (is_same_op{'p; or_op} = bfalse in bool => (is_same_op{'p; not_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op]))))))))) } -->
   sequent { <H> >- dest_bterm{'v; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y2}; l, r. inr{it}; d1, p, st2. 'G['p]} }

interactive agr_primG 'rho 'y :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- decide{'y;
         ty. ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
              ((all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
               ((nlc{'v} = btrue in bool) & (nmf{'v} & (nlt{'ty} = btrue in bool)))));
         r. exst z: int + int. (('v = tok2{inr{'z}} in BTerm{0}) &
              (nmo{inr{'z}} = omap{'rho; nmo{inr{'r}}} in int + unit))} } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; add_op} = bfalse in bool => (is_same_op{'p; sub_op} = bfalse in bool => (is_same_op{'p; mul_op} = bfalse in bool => (is_same_op{'p; lt_op} = bfalse in bool => (is_same_op{'p; le_op} = bfalse in bool => (is_same_op{'p; eq_op} = bfalse in bool => (is_same_op{'p; and_op} = bfalse in bool => (is_same_op{'p; or_op} = bfalse in bool => (is_same_op{'p; not_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op]))))))))) } -->
   sequent { <H> >- dest_bterm{'v; l, r. inr{it}; d1, p, st2. 'G2['p]} ~ dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. 'G['p]} }

interactive rsubPrim0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- agree2{'rho; 's; 'tau} } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- all p: Operator. (is_same_op{'p; add_op} = bfalse in bool => (is_same_op{'p; sub_op} = bfalse in bool => (is_same_op{'p; mul_op} = bfalse in bool => (is_same_op{'p; lt_op} = bfalse in bool => (is_same_op{'p; le_op} = bfalse in bool => (is_same_op{'p; eq_op} = bfalse in bool => (is_same_op{'p; and_op} = bfalse in bool => (is_same_op{'p; or_op} = bfalse in bool => (is_same_op{'p; not_op} = bfalse in bool => 'G['p] ~ 'G[tvar_op]))))))))) } -->
   sequent { <H> >- dest_bterm{substl{nth{'st; 0}; 's}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~
      dest_bterm{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}; l, r. inr{it}; d1, p, st2. 'G['p]} }


interactive noeff_prim :
   sequent { <H> >- all p: Operator. (is_same_op{'p; add_op} = bfalse in bool => (is_same_op{'p; sub_op} = bfalse in bool => (is_same_op{'p; mul_op} = bfalse in bool => (is_same_op{'p; lt_op} = bfalse in bool => (is_same_op{'p; le_op} = bfalse in bool => (is_same_op{'p; eq_op} = bfalse in bool => (is_same_op{'p; and_op} = bfalse in bool => (is_same_op{'p; or_op} = bfalse in bool => (is_same_op{'p; not_op} = bfalse in bool => rArg{'e; 'p; 'n} ~ rArg{'e; tvar_op; 'n}))))))))) }

(* The atom ladder's rsub forms (r90h.py): injS_bind2 / injS_bind2_ty with litfix, ren_ty_sq by tyopS_substl. *)
interactive injS_bind2b 'd 'op 'st 'dl 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 2 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y1}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y2}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl2}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ('n2 <= 'a => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}; 'dl2; 'n2} }

interactive injS_bind2_tyb 'd 'op 'st 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   [wf] sequent { <H> >- 'B in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 2 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- nlt{'A} = btrue in bool } -->
   sequent { <H> >- nlt{'B} = btrue in bool } -->
   sequent { <H> >- litfix{'rho; mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{inl{'A}}}; tok2{inl{'B}}}; nil; 'n} }

interactive rsub_ty_sq :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- no_cap{substl{'x; map{y. tok2{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- substl{'x; 's} ~ substl{'x; map{y. tok2{'y}; 'tau}} }

(* The node case of the Tait induction for the token-replacement lemma (renP_mk's form, with the five rsub motives). *)
interactive rsubP_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. rsubP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubArg{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubRest{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubEffa{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. rsubAl{'rho; 'c}} } -->
   sequent { <H> >- rsubP{'rho; mk_bterm{'d; 'op; 'st}} }

(* The token-replacement lemma's Tait induction: the five rsub motives hold on every term (ren_tait's form). *)
interactive rsub_tait :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- rsubP{'rho; 't} & rsubArg{'rho; 't} & rsubRest{'rho; 't} & rsubEffa{'rho; 't} & rsubAl{'rho; 't} }

(* The token-replacement lemma at depth 0: on a closed term whose literal names rho fixes, renaming the live names
   and shifting the fresh counter by an injective rho commutes with the runtime checker (tc2r_ren with litfix). *)
interactive tc2r_rsub0 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- litfix{'rho; 'e} = btrue in bool } -->
   sequent { <H> >- injS{'rho; 'e; 'dl; 'n} } -->
   sequent { <H> >- all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; 'e} ~ tc2r{'m; 'n; 'dl; 'e} }

(* A map by rho over a list whose members rho fixes is that list. *)
interactive map_fixl_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => 'rho 'a = 'a in int)) =>
      map{x. 'rho 'x; 'dl} = 'dl in list{int}) }

interactive map_fixl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => 'rho 'a = 'a in int) } -->
   sequent { <H> >- map{x. 'rho 'x; 'dl} ~ 'dl }

(* litfix depends on rho only at the names the term carries: rho fixing every name keeps litfix of the identity. *)
interactive litfix_fix_kids :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. ("assert"{litfix{lambda{z. 'z}; 'c}} =>
         ((all k: int. ("assert"{occ2{'k; 'c}} => 'rho 'k = 'k in int)) => "assert"{litfix{'rho; 'c}}))} =>
      ("assert"{list_ind{map{x. litfix{lambda{z. 'z}; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      ((all k: int. ("assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}} => 'rho 'k = 'k in int)) =>
      "assert"{list_ind{map{x. litfix{'rho; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}))) }

interactive litfix_fix_lit :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all st: list{BTerm}.
      ("assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{vdec{'h}; vdec{'h}}; bfalse}}} =>
      ((all k: int. ("assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'k}; bfalse}}} => 'rho 'k = 'k in int)) =>
      "assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{'rho vdec{'h}; vdec{'h}}; bfalse}}})) }

interactive litfix_fix_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all t: BTerm. ("assert"{litfix{lambda{z. 'z}; 't}} =>
      ((all k: int. ("assert"{occ2{'k; 't}} => 'rho 'k = 'k in int)) => "assert"{litfix{'rho; 't}})) }

interactive litfix_fix :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 't} = btrue in bool } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 't}} => 'rho 'k = 'k in int) } -->
   sequent { <H> >- litfix{'rho; 't} = btrue in bool }

(* The counter shift on a closed term: any two fresh counters above every name of the term and the live list
   check alike (tc2r_rsub0 at rho = id below N, the shift above). *)
interactive shift0 'N :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'N in int } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'e} = btrue in bool } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 'e}} => 'k < 'N) } -->
   sequent { <H> >- all k: int. ("assert"{lmem{'k; 'dl}} => 'k < 'N) } -->
   sequent { <H> >- 'N <= 'n } -->
   sequent { <H> >- 'N <= 'n2 } -->
   sequent { <H> >- tc2r{'m; 'n2; 'dl; 'e} ~ tc2r{'m; 'n; 'dl; 'e} }


(* alloc's body across the fresh name: the placeholder a_cvar n, live at the end of dl, becomes the region capv p
   (p fresh against the body and dl, p <= n), and the counter n + 1 becomes any n2 above p (rsub_tait at depth 1:
   rho = id below p, n |-> p, n + 1 + i |-> n2 + i). *)
interactive allocR :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'b} = 1 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 'b}} => 'k < 'p) } -->
   sequent { <H> >- all k: int. ("assert"{lmem{'k; 'dl}} => 'k < 'p) } -->
   sequent { <H> >- 'p <= 'n } -->
   sequent { <H> >- 'p < 'n2 } -->
   sequent { <H> >- tc2r{'m; 'n2; append{'dl; 'p :: nil}; subst{'b; capv{'p}}} ~
      tc2r{'m; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}} }

(* store's body across the consumed name: the placeholder a_cvar n, live at the end of dl, becomes the region capv k it
   stored through (k below n and named by neither the body nor dl), and the counter n + 1 becomes any n2 >= n
   (rsub_tait at depth 1: rho = id below n, n |-> k, n + 1 + i |-> n2 + i). *)
interactive storeR :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'b} = 1 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; 'b}} => ('a < 'n & ('a < 'k or 'k < 'a))) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => ('a < 'n & ('a < 'k or 'k < 'a))) } -->
   sequent { <H> >- 'k < 'n } -->
   sequent { <H> >- 'n <= 'n2 } -->
   sequent { <H> >- tc2r{'m; 'n2; append{'dl; 'k :: nil}; subst{'b; capv{'k}}} ~
      tc2r{'m; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}} }

(* a value across a type token: the placeholder a_tvar ty becomes a value v of that type (name-free, typed at every counter,
   no computation, no literal name or type token), and the counter n becomes any n2 >= n
   (rsub_tait at depth 1, tau = [inl ty], s = [v]: rho = id below n, n + i |-> n2 + i). *)
interactive valR :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'b} = 1 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; 'b}} => 'a < 'n) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => 'a < 'n) } -->
   sequent { <H> >- 'n <= 'n2 } -->
   sequent { <H> >- all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- nmf{'v} } -->
   sequent { <H> >- nlt{'ty} = btrue in bool } -->
   sequent { <H> >- tc2r{'m; 'n2; 'dl; subst{'b; 'v}} ~ tc2r{'m; 'n; 'dl; subst{'b; a_tvar{'ty}}} }

(* A numeral (L1's isNum, virl1_induct, which that theory does not export). *)
define unfold_isNum2 : isNum2{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; num_z_op}; btrue;
      ifthenelse{bor{is_same_op{'o; num_b0_op}; bor{is_same_op{'o; num_b1_op}; is_same_op{'o; num_neg_op}}}; 'q hd{'s};
      bfalse}}}}} 't

interactive_rw isNum2_var :
   ('l in nat) --> ('r in nat) -->
   isNum2{var{'l; 'r}} <--> bfalse

interactive_rw isNum2_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   isNum2{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; num_z_op}; btrue;
      ifthenelse{bor{is_same_op{'op; num_b0_op}; bor{is_same_op{'op; num_b1_op}; is_same_op{'op; num_neg_op}}}; isNum2{hd{'st}};
      bfalse}}

interactive isNum2_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum2{'t} in bool }

interactive isNum2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum2{'t} in bool }

(* L2's sort recogniser: L1's wfs (virl1_induct) over sig2, plus the constant unit and the two name forms, each with a
   numeral child.  BTerm is larger than OBJECT-L2's grammar (a name may sit in a numeral's, a type's or an operator's
   children); a prim's and an eff's operator node has no children (every operator of sig2 is nullary), and a prim's
   argument list has one or two atoms (sorts 3, 4, 5: tc2r and aeval read two arguments and never the list's tail).
   wfs2{2; e} is the arm's reading of "e is an L2 program" (declared, DECLARATIONS-L2). *)
define unfold_wfs2 : wfs2{'k; 't} <-->
   fix{q. lambda{k. lambda{t. dest_bterm{'t; l, r. beq_int{'k; 0}; d, o, s.
      ifthenelse{beq_int{'k; 0};
         ifthenelse{bor{is_same_op{'o; num_z_op}; bor{is_same_op{'o; num_b0_op}; bor{is_same_op{'o; num_b1_op}; is_same_op{'o; num_neg_op}}}}; isNum2{'t};
         ifthenelse{bor{is_same_op{'o; true_op}; is_same_op{'o; false_op}}; btrue;
         ifthenelse{is_same_op{'o; unit_val_op}; btrue;
         ifthenelse{is_same_op{'o; cvar_op}; isNum2{hd{'s}};
         ifthenelse{is_same_op{'o; capv_op}; isNum2{hd{'s}};
         ifthenelse{is_same_op{'o; prim_op};
            dest_bterm{hd{'s}; l1, r1. bfalse; d1, p, s1. band{beq_int{length{'s1}; 0}; 'q 3 hd{tl{'s}}}};
         ifthenelse{is_same_op{'o; lam_op}; band{is_tyterm2{hd{'s}}; 'q 2 hd{tl{'s}}};
         ifthenelse{is_same_op{'o; fix_op}; band{is_tyterm2{hd{'s}}; band{is_tyterm2{hd{tl{'s}}}; 'q 2 hd{tl{tl{'s}}}}};
         bfalse}}}}}}}};
      ifthenelse{beq_int{'k; 1};
         ifthenelse{is_same_op{'o; nil_op}; btrue;
         ifthenelse{is_same_op{'o; cons_op}; band{'q 0 hd{'s}; 'q 1 hd{tl{'s}}}; bfalse}};
      ifthenelse{beq_int{'k; 3};
         ifthenelse{is_same_op{'o; cons_op}; band{'q 0 hd{'s}; 'q 4 hd{tl{'s}}}; bfalse};
      ifthenelse{beq_int{'k; 4};
         ifthenelse{is_same_op{'o; nil_op}; btrue;
         ifthenelse{is_same_op{'o; cons_op}; band{'q 0 hd{'s}; 'q 5 hd{tl{'s}}}; bfalse}};
      ifthenelse{beq_int{'k; 5};
         ifthenelse{is_same_op{'o; nil_op}; btrue; bfalse};
         ifthenelse{is_same_op{'o; ret_op}; 'q 0 hd{'s};
         ifthenelse{is_same_op{'o; let_op}; band{is_tyterm2{hd{'s}}; band{'q 2 hd{tl{'s}}; 'q 2 hd{tl{tl{'s}}}}};
         ifthenelse{is_same_op{'o; eff_op};
            band{is_tyterm2{hd{'s}}; dest_bterm{hd{tl{'s}}; l2, r2. bfalse; d2, o2, s2.
               band{beq_int{length{'s2}; 0}; band{'q 1 hd{tl{tl{'s}}}; 'q 2 hd{tl{tl{tl{'s}}}}}}}};
         ifthenelse{is_same_op{'o; app_op}; band{'q 0 hd{'s}; 'q 0 hd{tl{'s}}};
         ifthenelse{is_same_op{'o; if_op}; band{'q 0 hd{'s}; band{'q 2 hd{tl{'s}}; 'q 2 hd{tl{tl{'s}}}}};
         bfalse}}}}}}}}}}}}}} 'k 't

interactive_rw wfs2_var :
   ('l in nat) --> ('r in nat) -->
   wfs2{'k; var{'l; 'r}} <--> beq_int{'k; 0}

interactive_rw wfs2_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   wfs2{'k; mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{beq_int{'k; 0};
         ifthenelse{bor{is_same_op{'op; num_z_op}; bor{is_same_op{'op; num_b0_op}; bor{is_same_op{'op; num_b1_op}; is_same_op{'op; num_neg_op}}}}; isNum2{mk_bterm{'d; 'op; 'st}};
         ifthenelse{bor{is_same_op{'op; true_op}; is_same_op{'op; false_op}}; btrue;
         ifthenelse{is_same_op{'op; unit_val_op}; btrue;
         ifthenelse{is_same_op{'op; cvar_op}; isNum2{hd{'st}};
         ifthenelse{is_same_op{'op; capv_op}; isNum2{hd{'st}};
         ifthenelse{is_same_op{'op; prim_op};
            dest_bterm{hd{'st}; l1, r1. bfalse; d1, p, s1. band{beq_int{length{'s1}; 0}; wfs2{3; hd{tl{'st}}}}};
         ifthenelse{is_same_op{'op; lam_op}; band{is_tyterm2{hd{'st}}; wfs2{2; hd{tl{'st}}}};
         ifthenelse{is_same_op{'op; fix_op}; band{is_tyterm2{hd{'st}}; band{is_tyterm2{hd{tl{'st}}}; wfs2{2; hd{tl{tl{'st}}}}}};
         bfalse}}}}}}}};
      ifthenelse{beq_int{'k; 1};
         ifthenelse{is_same_op{'op; nil_op}; btrue;
         ifthenelse{is_same_op{'op; cons_op}; band{wfs2{0; hd{'st}}; wfs2{1; hd{tl{'st}}}}; bfalse}};
      ifthenelse{beq_int{'k; 3};
         ifthenelse{is_same_op{'op; cons_op}; band{wfs2{0; hd{'st}}; wfs2{4; hd{tl{'st}}}}; bfalse};
      ifthenelse{beq_int{'k; 4};
         ifthenelse{is_same_op{'op; nil_op}; btrue;
         ifthenelse{is_same_op{'op; cons_op}; band{wfs2{0; hd{'st}}; wfs2{5; hd{tl{'st}}}}; bfalse}};
      ifthenelse{beq_int{'k; 5};
         ifthenelse{is_same_op{'op; nil_op}; btrue; bfalse};
         ifthenelse{is_same_op{'op; ret_op}; wfs2{0; hd{'st}};
         ifthenelse{is_same_op{'op; let_op}; band{is_tyterm2{hd{'st}}; band{wfs2{2; hd{tl{'st}}}; wfs2{2; hd{tl{tl{'st}}}}}};
         ifthenelse{is_same_op{'op; eff_op};
            band{is_tyterm2{hd{'st}}; dest_bterm{hd{tl{'st}}; l2, r2. bfalse; d2, o2, s2.
               band{beq_int{length{'s2}; 0}; band{wfs2{1; hd{tl{tl{'st}}}}; wfs2{2; hd{tl{tl{tl{'st}}}}}}}}};
         ifthenelse{is_same_op{'op; app_op}; band{wfs2{0; hd{'st}}; wfs2{0; hd{tl{'st}}}};
         ifthenelse{is_same_op{'op; if_op}; band{wfs2{0; hd{'st}}; band{wfs2{2; hd{tl{'st}}}; wfs2{2; hd{tl{tl{'st}}}}}};
         bfalse}}}}}}}}}}

interactive wfs2_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wfs2{'k; 't} in bool }

interactive wfs2_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wfs2{'k; 't} in bool }

(* Binding keeps the grammar: n binders over a term change none of isNum2, is_tyterm2, wfs2 (the substitution lemma's
   high-variable case reaches bind{n; v}). *)
interactive isNum2_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum2{bind{'m; 't}} = isNum2{'t} in bool }

interactive isNum2_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isNum2{bind{'m; 't}} ~ isNum2{'t} }

interactive is_tyterm2_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm2{bind{'m; 't}} = is_tyterm2{'t} in bool }

interactive is_tyterm2_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm2{bind{'m; 't}} ~ is_tyterm2{'t} }

(* An operator node's no-children test reads through binders. *)
interactive dest_len0_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'W in bool } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- dest_bterm{bind{'m; 'c}; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}} =
      dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}} in bool }

interactive dest_len0_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'W in bool } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- dest_bterm{bind{'m; 'c}; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}} ~
      dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}} }

interactive wfs2_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- all k: int. wfs2{'k; bind{'m; 't}} = wfs2{'k; 't} in bool }

interactive wfs2_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- wfs2{'k; bind{'m; 't}} ~ wfs2{'k; 't} }

(* Instantiating outer binders keeps the grammar's leaves (they hold no variable). *)
interactive isNum2_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{isNum2{'x}} => "assert"{isNum2{substl{'x; 's}}})) }

interactive is_tyterm2_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{is_tyterm2{'x}} => "assert"{is_tyterm2{substl{'x; 's}}})) }

(* An operator node's no-children test: its inner fact, and the test across instantiation. *)
interactive dest_len0_W 'c :
   [wf] sequent { <H> >- 'W in bool } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}}} } -->
   sequent { <H> >- "assert"{'W} }

interactive dest_len0_substl 'W :
   [wf] sequent { <H> >- 'sv in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'W in bool } -->
   [wf] sequent { <H> >- 'W2 in bool } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- length{'sv} <= bdepth{'c} } -->
   sequent { <H> >- "assert"{dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}}} } -->
   sequent { <H> >- "assert"{'W2} } -->
   sequent { <H> >- "assert"{dest_bterm{substl{'c; 'sv}; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W2}}} }

(* Instantiating outer binders by grammatical atoms keeps a term grammatical: the substitution lemma for wfs2. *)
interactive wfs2_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all_list{'s; v. "assert"{wfs2{0; 'v}}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => all k: int. ("assert"{wfs2{'k; 'x}} => "assert"{wfs2{'k; substl{'x; 's}}})) }

(* One closed grammatical atom for one binder (l2step's substitutions): the term stays grammatical. *)
interactive wfs2_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- "assert"{wfs2{0; 'v}} } -->
   sequent { <H> >- "assert"{wfs2{'k; 't}} } -->
   sequent { <H> >- "assert"{wfs2{'k; subst{'t; 'v}}} }

(* O95 Y5 domain, vir's ruling (A') @97,501,252, declared D9 (DECLARATIONS-L2): the object's scoping read in the arm's
   placeholder encoding. OBJECT-L2 §4's Delta is a linear context of capability VARIABLES, so every literal name of e is
   in dl, and every name in dl is below the checker's counter n (the counter's freshness, which tc2 and tc2r never check). *)
define unfold_scoped : scoped{'n; 'dl; 'e} <-->
   ((all k: int. ("assert"{occ2{'k; 'e}} => "assert"{lmem{'k; 'dl}})) &
    (all k: int. ("assert"{lmem{'k; 'dl}} => 'k < 'n)))

interactive scoped_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- scoped{'n; 'dl; 'e} Type }

(* O95 Y5 step 7 (tc2r_names): every name a typed term holds is live in its context or at or above the counter.
   The conclusion at one term: on a typing, a name of e is in dl (expression mode) or is not below n. *)
define unfold_nmC : nmC{'m; 'n; 'dl; 'e} <-->
   (all T: BTerm{0}. (tc2r{'m; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit =>
      all k: int. ("assert"{occ2{'k; 'e}} => (("assert"{'m} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k))))

(* Type tokens are name-free. *)
define unfold_tokN : tokN{'tau} <--> all_list{'tau; y. "assert"{decide{'y; ty. nlt{'ty}; r. btrue}}}

(* The motive: on a grammatical OPEN t (wfs2 at the mode's sort), every token instance satisfies nmC. *)
define unfold_namP : namP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => tokN{'tau} =>
      all m: bool. ("assert"{wfs2{ifthenelse{'m; 2; 0}; 't}} =>
         all n: int. all dl: list{int}. nmC{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}}))

(* The prim branch's two list readers (pargP's and prestP's bodies), on a sort-3 and a sort-4 argument list. *)
define unfold_pargN : pargN{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => tokN{'tau} => "assert"{wfs2{3; 't}} =>
      all p: Operator. all n: int. all T: BTerm{0}.
         (dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l2, r2. inr{it}; d2, c1, as1.
            ifthenelse{is_same_op{'c1; cons_op};
               decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
                  dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
                     ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
                     ifthenelse{is_same_op{'c2; cons_op};
                        decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
                  x. inr{it}};
               inr{it}}} = inl{'T} in BTerm{0} + unit =>
         all k: int. ("assert"{occ2{'k; substl{'t; map{y. tok2{'y}; 'tau}}}} => 'n <= 'k)))

define unfold_prestN : prestN{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => tokN{'tau} => "assert"{wfs2{4; 't}} =>
      all p: Operator. all t1: BTerm{0}. all n: int. all T: BTerm{0}.
         (dest_bterm{substl{'t; map{y. tok2{'y}; 'tau}}; l3, r3. inr{it}; d3, c2, as2.
            ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
            ifthenelse{is_same_op{'c2; cons_op};
               decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}} = inl{'T} in BTerm{0} + unit =>
         all k: int. ("assert"{occ2{'k; substl{'t; map{y. tok2{'y}; 'tau}}}} => 'n <= 'k)))

(* A sort-5 list (nil) holds no name. *)
define unfold_nilN : nilN{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => "assert"{wfs2{5; 't}} =>
      all k: int. occ2{'k; substl{'t; map{y. tok2{'y}; 'tau}}} = bfalse in bool)

(* The eff branch's argument list (effaP's shape): a typed position holds no name below the counter. *)
define unfold_effN : effN{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => tokN{'tau} => "assert"{wfs2{1; 't}} =>
      all n: int. all i: nat. all T: BTerm{0}.
         (decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'i; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'i}}; inr{it}}; x. inr{it}} = inl{'T} in BTerm{0} + unit =>
         all k: int. ("assert"{decide{Virl2_typing!argl{substl{'t; map{y. tok2{'y}; 'tau}}}; xs.
            ifthenelse{lt_bool{'i; length{'xs}}; occ2{'k; nth{'xs; 'i}}; bfalse}; x. bfalse}} => 'n <= 'k)))

interactive nmC_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; 'e} Type }

interactive tokN_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- tokN{'tau} Type }

(* A token in atom mode: a type token is name-free, a name token is not an atom (tok_val, occ_tok). *)
interactive nmC_tok :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- all y: BTerm{0} + (int + int). ("assert"{decide{'y; ty. nlt{'ty}; r. btrue}} => nmC{bfalse; 'n; 'dl; tok2{'y}}) }

interactive namP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- namP{var{'l; 'r}} }

interactive pargN_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- pargN{var{'l; 'r}} }

interactive prestN_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- prestN{var{'l; 'r}} }

interactive effN_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- effN{var{'l; 'r}} }

interactive nilN_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- nilN{var{'l; 'r}} }

(* L1's union_split / res_sq at int + unit (cn2's type). *)
interactive union_split_iu :
   [wf] sequent { <H> >- 'x in int + unit } -->
   sequent { <H> >- (exst j: int. 'x = inl{'j} in int + unit) or (exst u: unit. 'x = inr{'u} in int + unit) }

interactive res_sq_iu :
   sequent { <H> >- 'x = 'y in int + unit } -->
   sequent { <H> >- 'x ~ 'y }

interactive cn2_cases 'a :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [main] sequent { <H>; jx: int; cn2{'a} = inl{'jx} in int + unit >- 'C } -->
   [main] sequent { <H>; ux: unit; cn2{'a} = inr{'ux} in int + unit >- 'C } -->
   sequent { <H> >- 'C }

(* ret's name test: a one-element list whose head is j holds j. *)
interactive lmem_hd :
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{band{beq_int{length{'l}; 1}; beq_int{hd{'l}; 'j}}} => "assert"{lmem{'j; 'l}}) }

(* Reading nmC at one typing and one occurrence. *)
interactive nmC_use 'e 'T :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; 'e} } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{occ2{'k; 'e}} } -->
   sequent { <H> >- ("assert"{'m} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nmC_use0 'dl 'e 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- nmC{bfalse; 'n; 'dl; 'e} } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{occ2{'k; 'e}} } -->
   sequent { <H> >- 'n <= 'k }

(* A child's goal at a bigger counter with a child list transfers to the parent's goal when every name of the child list
   is the parent's or at least n. *)
interactive nm_mono 'l :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'l}}) or 'n +@ 1 <= 'k } -->
   sequent { <H> >- "assert"{lmem{'k; 'l}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

(* The child lists tc2r builds, each inside dl plus n. *)
interactive lm_lfilt2 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; lfilt2{'e; 'dl}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_lfiltn2 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; lfiltn2{'e; 'dl}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_lfiltn2s :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; append{lfiltn2{'e; 'dl}; 'n :: nil}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_snoc :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; append{'dl; 'n :: nil}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_lrem :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; lrem{'j; 'dl}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_lrems :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; append{lrem{'j; 'dl}; 'n :: nil}}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

interactive lm_self :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} => ("assert"{lmem{'k; 'dl}} or 'n <= 'k) }

(* The eff branch's later arguments exist once the length test passed. *)
interactive hd1_wf_aux :
   sequent { <H> >- all xs: list{BTerm{0}}. ("assert"{beq_int{length{'xs}; 2}} => hd{tl{'xs}} in BTerm{0}) }

interactive hd1_wf :
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{beq_int{length{'xs}; 2}} } -->
   sequent { <H> >- hd{tl{'xs}} in BTerm{0} }

interactive len_tl_aux :
   sequent { <H> >- all xs: list{BTerm{0}}. (1 <= length{'xs} => length{tl{'xs}} = length{'xs} -@ 1 in int) }

interactive hd2_wf :
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{beq_int{length{'xs}; 3}} } -->
   sequent { <H> >- hd{tl{tl{'xs}}} in BTerm{0} }

interactive hd1c_wf :
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   sequent { <H> >- "assert"{beq_int{length{'xs}; 3}} } -->
   sequent { <H> >- hd{tl{'xs}} in BTerm{0} }

(* step 7's branch lemmas, each over abstract children (tc2r_*_case's shape): an occurrence in a child gives the goal. *)
interactive nm_ret_case 'a 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{cn2{'a};
      j. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'j}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2r{bfalse; 'n; nil; 'a}; inr{it}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; 'a} } -->
   sequent { <H> >- all j: int. (cn2{'a} = inl{'j} in int + unit => 'j = 'k in int) } -->
   sequent { <H> >- "assert"{occ2{'k; 'a}} } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_let_case 'ty 'e1 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{'ty}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1} } -->
   sequent { <H> >- nmC{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- nmC{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} } -->
   sequent { <H> >- "assert"{occ2{'k; 'e1}} or ("assert"{occ2{'k; subst{'b; a_cvar{'n}}}} & "assert"{occ2{'k; subst{'b; a_tvar{'ty}}}}) } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_app_case 'a1 'a2 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
      decide{tc2r{bfalse; 'n; nil; 'a1}; tfun. decide{tc2r{bfalse; 'n; nil; 'a2}; targ.
         tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; 'a1} } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; 'a2} } -->
   sequent { <H> >- "assert"{occ2{'k; 'a1}} or "assert"{occ2{'k; 'a2}} } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_if_case 'a 'e1 'e2 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{tc2r{bfalse; 'n; nil; 'a}; tb. decide{tc2r{btrue; 'n; 'dl; 'e1}; t1. decide{tc2r{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; 'a} } -->
   sequent { <H> >- nmC{btrue; 'n; 'dl; 'e1} } -->
   sequent { <H> >- nmC{btrue; 'n; 'dl; 'e2} } -->
   sequent { <H> >- "assert"{occ2{'k; 'a}} or ("assert"{occ2{'k; 'e1}} or "assert"{occ2{'k; 'e2}}) } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_lam_case 'ty 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{'ty}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{no_cap{'ty};
      decide{tc2r{btrue; 'n; nil; subst{'b; a_tvar{'ty}}}; t2.
         ifthenelse{no_cap{'t2}; inl{ty_arrow{'ty; 't2}}; inr{it}}; x. inr{it}}; inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} } -->
   sequent { <H> >- "assert"{occ2{'k; subst{'b; a_tvar{'ty}}}} } -->
   sequent { <H> >- ("assert"{bfalse} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_fix_case 'ty1 'ty2 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{no_cap{'ty1}; no_cap{'ty2}};
      decide{tc2r{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}; t2.
         ifthenelse{ty_eq2{'t2; 'ty2}; inl{ty_arrow{'ty1; 'ty2}}; inr{it}}; x. inr{it}}; inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} } -->
   sequent { <H> >- "assert"{occ2{'k; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}}} } -->
   sequent { <H> >- ("assert"{bfalse} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_alloc_case 'ty 'xs 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}};
      decide{tc2r{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
         tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}}; inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; hd{'xs}} } -->
   sequent { <H> >- nmC{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- "assert"{occ2{'k; hd{'xs}}} or "assert"{occ2{'k; subst{'b; a_cvar{'n}}}} } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_load_case 'ty 'xs 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{ty_int}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
            tc2r{btrue; 'n +@ 1; 'dl; subst{'b; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; hd{tl{'xs}}} } -->
   sequent { <H> >- nmC{btrue; 'n +@ 1; 'dl; subst{'b; a_tvar{ty_int}}} } -->
   sequent { <H> >- all j: int. (cn2{hd{'xs}} = inl{'j} in int + unit => ("assert"{occ2{'k; hd{'xs}}} => 'j = 'k in int)) } -->
   sequent { <H> >- "assert"{occ2{'k; hd{'xs}}} or ("assert"{occ2{'k; hd{tl{'xs}}}} or "assert"{occ2{'k; subst{'b; a_tvar{ty_int}}}}) } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_store_case 'ty 'xs 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
            ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
               tc2r{btrue; 'n +@ 1; append{lrem{'j; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}}; inr{it}};
            x. inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; hd{tl{'xs}}} } -->
   sequent { <H> >- nmC{bfalse; 'n; nil; hd{tl{tl{'xs}}}} } -->
   sequent { <H> >- all j: int. nmC{btrue; 'n +@ 1; append{lrem{'j; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- all j: int. (cn2{hd{'xs}} = inl{'j} in int + unit => ("assert"{occ2{'k; hd{'xs}}} => 'j = 'k in int)) } -->
   sequent { <H> >- "assert"{occ2{'k; hd{'xs}}} or ("assert"{occ2{'k; hd{tl{'xs}}}} or ("assert"{occ2{'k; hd{tl{tl{'xs}}}}} or "assert"{occ2{'k; subst{'b; a_cvar{'n}}}})) } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

interactive nm_free_case 'ty 'xs 'b 'T :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{ty_unit}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_unit}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         tc2r{btrue; 'n +@ 1; lrem{'j; 'dl}; subst{'b; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all j: int. nmC{btrue; 'n +@ 1; lrem{'j; 'dl}; subst{'b; a_tvar{ty_unit}}} } -->
   sequent { <H> >- all j: int. (cn2{hd{'xs}} = inl{'j} in int + unit => ("assert"{occ2{'k; hd{'xs}}} => 'j = 'k in int)) } -->
   sequent { <H> >- "assert"{occ2{'k; hd{'xs}}} or "assert"{occ2{'k; subst{'b; a_tvar{ty_unit}}}} } -->
   sequent { <H> >- ("assert"{btrue} & "assert"{lmem{'k; 'dl}}) or 'n <= 'k }

(* A list of BTerms is nil or a cons, with the cons's head and tail NAMED (hx, tx) so later steps can cite them. *)
interactive list_cases_bt 'l :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   [main] sequent { <H>; 'l = nil in list{BTerm} >- 'C } -->
   [main] sequent { <H>; hx: BTerm; tx: list{BTerm}; 'l = cons{'hx; 'tx} in list{BTerm} >- 'C } -->
   sequent { <H> >- 'C }

interactive len0_nil :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- length{'l} = 0 in int } -->
   sequent { <H> >- 'l = nil in list{BTerm} }

interactive occl_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- list_ind{map{x. occ2{'k; 'x}; 'l}; bfalse; h, tl, r. bor{'h; 'r}} in bool }

interactive hdt0_wf :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'l} } -->
   sequent { <H> >- hd{'l} in BTerm }

interactive hdt1_wf :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 2 <= length{'l} } -->
   sequent { <H> >- hd{tl{'l}} in BTerm }

interactive hdt2_wf :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 3 <= length{'l} } -->
   sequent { <H> >- hd{tl{tl{'l}}} in BTerm }

(* An occurrence in a list of kids is an occurrence in one kid (the node decomposition, by the kid count). *)
interactive occ2_l1 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (length{'st} = 1 in int =>
      ("assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}} => "assert"{occ2{'k; nth{'st; 0}}})) }

interactive occ2_l2 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (length{'st} = 2 in int =>
      ("assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}} => ("assert"{occ2{'k; nth{'st; 0}}} or "assert"{occ2{'k; nth{'st; 1}}}))) }

interactive occ2_l3 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (length{'st} = 3 in int =>
      ("assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}} => ("assert"{occ2{'k; nth{'st; 0}}} or ("assert"{occ2{'k; nth{'st; 1}}} or "assert"{occ2{'k; nth{'st; 2}}})))) }

interactive occ2_l4 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (length{'st} = 4 in int =>
      ("assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}} => ("assert"{occ2{'k; nth{'st; 0}}} or ("assert"{occ2{'k; nth{'st; 1}}} or ("assert"{occ2{'k; nth{'st; 2}}} or "assert"{occ2{'k; nth{'st; 3}}}))))) }

(* A name atom carries one name: cn2 and occ2 read the same first numeral kid (cvar_name / capbase / occ2's name branch). *)
interactive cn2_occ2_eq :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all t: BTerm. all j: int. (cn2{'t} = inl{'j} in int + unit => ("assert"{occ2{'k; 't}} => 'j = 'k in int)) }

(* A numeral holds no name (its operators are not name operators, and its one kid is a numeral). *)
interactive isNum2_occ2 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all t: BTerm. ("assert"{isNum2{'t}} => occ2{'k; 't} = bfalse in bool) }

(* An annotation and a numeral stay name-free under token instantiation. *)
interactive occ2_tyinst :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{is_tyterm2{'x}} } -->
   sequent { <H> >- occ2{'k; substl{'x; map{y. tok2{'y}; 'tau}}} = bfalse in bool }

interactive occ2_numinst :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{isNum2{'x}} } -->
   sequent { <H> >- occ2{'k; substl{'x; map{y. tok2{'y}; 'tau}}} = bfalse in bool }

(* Part 95: occ2 is monotone under one more token on a term whose name atoms read a var-free kid (the binder kids of step 7). *)
interactive isNum2_nvar :
   sequent { <H> >- all t: BTerm. ("assert"{isNum2{'t}} => nvar{'t} = btrue in bool) }

(* Every name atom's first kid is var-free (so substitution leaves its reading alone); occ2's name branch, read as a guard. *)
define unfold_nmok : nmok{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}};
         list_ind{'st; btrue; h, tl, r. nvar{'h}};
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive nmok_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nmok{'t} in bool }

interactive nmok_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nmok{'t} in bool }

(* An nmok node that is no name atom has nmok children (nlt_kids' shape). *)
interactive nmok_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. nmok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{nmok{'c}}}) }

(* The node case's kid obligation (occ2_snoc_kids' shape, an implication). *)
interactive occ2_mono_kids :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. ((length{'tau} +@ 1) <= 'd => (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. ((length{'tau} +@ 1) <= bdepth{'c} => ("assert"{nmok{'c}} =>
         ("assert"{occ2{'a; substl{'c; map{z. tok2{'z}; 'tau}}}} => "assert"{occ2{'a; substl{'c; map{z. tok2{'z}; append{'tau; 'y :: nil}}}}})))} =>
      (all_list{'st; c. "assert"{nmok{'c}}} =>
      ("assert"{list_ind{map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; 'tau}}; 'st}}; bfalse; h, tl, r. bor{'h; 'r}}} =>
       "assert"{list_ind{map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; append{'tau; 'y :: nil}}}; 'st}}; bfalse; h, tl, r. bor{'h; 'r}}}))))) }

(* occ2 is monotone under one more token: a name the open instance holds, the instance at one more binder holds. *)
interactive occ2_mono_aux :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all x: BTerm. ((length{'tau} +@ 1) <= bdepth{'x} => ("assert"{nmok{'x}} =>
      ("assert"{occ2{'a; substl{'x; map{z. tok2{'z}; 'tau}}}} => "assert"{occ2{'a; substl{'x; map{z. tok2{'z}; append{'tau; 'y :: nil}}}}}))) }

(* Part 96: a grammatical term satisfies nmok (wfs2 => nmok), so occ2 is monotone on wfs2 terms under one more token. *)
interactive isNum2_nlt :
   sequent { <H> >- all t: BTerm. ("assert"{isNum2{'t}} => nlt{'t} = btrue in bool) }

interactive nlt_nmok_laux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. (nlt{'c} = btrue in bool => nmok{'c} = btrue in bool)} =>
      ("assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
       "assert"{list_ind{map{x. nmok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}})) }

(* A term with no literal name has no name atom to guard. *)
interactive nlt_nmok :
   sequent { <H> >- all t: BTerm. (nlt{'t} = btrue in bool => nmok{'t} = btrue in bool) }

(* A node with no children (an operator node of a prim or an eff) is nmok. *)
interactive nokids_nmok :
   [wf] sequent { <H> >- 'W in bool } -->
   sequent { <H> >- all c: BTerm. ("assert"{dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}}} => "assert"{nmok{'c}}) }

(* The kid-list readers of nmok, one head at a time (the wfs2 tree names its kids as hd{tl{..}}). *)
interactive ll_nil :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- length{'st} = 0 in int } -->
   sequent { <H> >- "assert"{list_ind{map{x. nmok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} }

interactive ll_step :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- "assert"{nmok{hd{'st}}} } -->
   sequent { <H> >- "assert"{list_ind{map{x. nmok{'x}; tl{'st}}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- "assert"{list_ind{map{x. nmok{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} }

interactive ll_name :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- "assert"{isNum2{hd{'st}}} } -->
   sequent { <H> >- "assert"{list_ind{'st; btrue; h, tl, r. nvar{'h}}} }

(* The walk's induction hypothesis at the head, and down the tail. *)
interactive ihd 'k :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- all_list{'st; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{nmok{'c}})} } -->
   sequent { <H> >- "assert"{wfs2{'k; hd{'st}}} } -->
   sequent { <H> >- "assert"{nmok{hd{'st}}} }

interactive itl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- all_list{'st; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{nmok{'c}})} } -->
   sequent { <H> >- all_list{tl{'st}; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{nmok{'c}})} }

(* The walk's list helpers: a nonempty kid list's tail, its length, and the two leaf kinds (an annotation, a numeral). *)
interactive tl_wfb :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'l} } -->
   sequent { <H> >- tl{'l} in list{BTerm} }

interactive lenk :
   [wf] sequent { <H> >- 'l in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'l} } -->
   sequent { <H> >- length{tl{'l}} = length{'l} -@ 1 in int }

interactive ty_nmok :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{is_tyterm2{'c}} } -->
   sequent { <H> >- "assert"{nmok{'c}} }

interactive num_nmok :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{isNum2{'c}} } -->
   sequent { <H> >- "assert"{nmok{'c}} }

(* wfs2 => nmok: every name atom of a grammatical term has a numeral, hence var-free, kid. *)
interactive wfs2_nmok :
   sequent { <H> >- all x: BTerm. all k: int. ("assert"{wfs2{'k; 'x}} => "assert"{nmok{'x}}) }

(* LEFT 1 of step 7: occ2 is monotone under one more token on a grammatical open term. *)
interactive occ2_mono 'k :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- (length{'tau} +@ 1) <= bdepth{'x} } -->
   sequent { <H> >- "assert"{wfs2{'k; 'x}} } -->
   sequent { <H> >- "assert"{occ2{'a; substl{'x; map{z. tok2{'z}; 'tau}}}} } -->
   sequent { <H> >- "assert"{occ2{'a; substl{'x; map{z. tok2{'z}; append{'tau; 'y :: nil}}}}} }

(* Part 97 (LEFT 2 of step 7): the motive at a node's kid instances (tc2rP_inst0/1/2's shapes), and tokN under one more token. *)
interactive tokN_snoc :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- "assert"{decide{'y; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- all tau: list{BTerm{0} + (int + int)}. (tokN{'tau} => tokN{append{'tau; 'y :: nil}}) }

interactive namP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- namP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tokN{'tau} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'c}} } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} }

interactive namP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- namP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tokN{'tau} } -->
   sequent { <H> >- "assert"{decide{'y; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'c}} } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

interactive namP_inst2 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- namP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- tokN{'tau} } -->
   sequent { <H> >- "assert"{decide{'y1; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- "assert"{decide{'y2; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'c}} } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} }

(* Part 98: occ2 on an open binder kid's instance is occ2 on the kid's one- and two-token instance (occ2_mono, namP_inst1/2's sqSubst). *)
interactive occ2_inst1 'k :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- (length{'tau} +@ 1) <= bdepth{'c} } -->
   sequent { <H> >- "assert"{wfs2{'k; 'c}} } -->
   sequent { <H> >- "assert"{occ2{'a; substl{'c; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{occ2{'a; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}}} }

interactive occ2_inst2 'k :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- (length{'tau} +@ 2) <= bdepth{'c} } -->
   sequent { <H> >- "assert"{wfs2{'k; 'c}} } -->
   sequent { <H> >- "assert"{occ2{'a; substl{'c; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{occ2{'a; subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}}} }

(* Part 98: a type annotation's instance has no name; a binder kid's one- and two-token instances are closed. *)
interactive ty_inst_nlt :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{is_tyterm2{'x}} } -->
   sequent { <H> >- "assert"{nlt{substl{'x; map{y. tok2{'y}; 'tau}}}} }

interactive nlt_arrow :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- "assert"{nlt{'a}} } -->
   sequent { <H> >- "assert"{nlt{'b}} } -->
   sequent { <H> >- "assert"{nlt{ty_arrow{'a; 'b}}} }

(* A checker branch over a node's operator that returned inl came from some operator (prim's and eff's dest_bterm). *)
interactive dest_inl 't 'T :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H>; o: Operator >- 'F['o] in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'t; l, r. inr{it}; d, o, st. 'F['o]} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst o: Operator. 'F['o] = inl{'T} in BTerm{0} + unit }

(* A childless node holds no name; nor does the instance of an operator leaf (prim's operator, eff's effect). *)
interactive occ2_node0 :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all u: BTerm. ("assert"{dest_bterm{'u; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; btrue}}} => occ2{'k; 'u} = bfalse in bool) }

interactive occ2_op0 'W :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'W in bool } -->
   sequent { <H> >- length{'tau} <= bdepth{'c} } -->
   sequent { <H> >- "assert"{dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}}} } -->
   sequent { <H> >- occ2{'k; substl{'c; map{y. tok2{'y}; 'tau}}} = bfalse in bool }

interactive substl_tok21_wf :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}} in BTerm{0} }

interactive substl_tok22_wf :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y1 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 2 in int } -->
   sequent { <H> >- subst{subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}} in BTerm{0} }

(* Part 98b: eff's two list steps — argl's union, named (union_cases / dec_cases at list{BTerm} + unit), and an occurrence in
   an argument list is an occurrence in one of its arguments. *)
interactive union_split_lu :
   [wf] sequent { <H> >- 'x in list{BTerm} + unit } -->
   sequent { <H> >- (exst xs: list{BTerm}. 'x = inl{'xs} in list{BTerm} + unit) or (exst u: unit. 'x = inr{'u} in list{BTerm} + unit) }

interactive union_cases_l 'x :
   [wf] sequent { <H> >- 'x in list{BTerm} + unit } -->
   [main] sequent { <H>; dxs: list{BTerm}; 'x = inl{'dxs} in list{BTerm} + unit >- 'C } -->
   [main] sequent { <H>; dv: unit; 'x = inr{'dv} in list{BTerm} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive res_sq_l :
   sequent { <H> >- 'x = 'y in list{BTerm} + unit } -->
   sequent { <H> >- 'x ~ 'y }

interactive decl_cases 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in list{BTerm} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in BTerm{0} + unit } -->
   [main] sequent { <H>; dxs: list{BTerm}; 'x = inl{'dxs} in list{BTerm} + unit; 'F['dxs] = inl{'R} in BTerm{0} + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive occ2_argl :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all A: BTerm. all xs: list{BTerm}. (Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit =>
      ("assert"{occ2{'k; 'A}} => "assert"{list_ind{map{x. occ2{'k; 'x}; 'xs}; bfalse; h, tl, r. bor{'h; 'r}}})) }

interactive argl_cl :
   sequent { <H> >- all A: BTerm. all xs: list{BTerm}. (bdepth{'A} = 0 in int => (Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit => 'xs in list{BTerm{0}})) }

(* Part 98 (LEFT 3 of step 7): the node step of the five-motive Tait for tc2r_names (tc2rP_mk's shape). *)
interactive namP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. namP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargN{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestN{'c}} } -->
   sequent { <H> >- all_list{'st; c. nilN{'c}} } -->
   sequent { <H> >- all_list{'st; c. effN{'c}} } -->
   sequent { <H> >- namP{mk_bterm{'d; 'op; 'st}} }
(* Part 99 (LEFT 4 of step 7): the node steps of the list motives (sorts 5, 4, 3, 1), the five-motive Tait, tc2r_names. *)
(* effN's occurrence reader at a position is a boolean (the guard makes the position an index). *)
interactive occat_wf {| intro [] |} :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- decide{Virl2_typing!argl{'A}; xs. ifthenelse{lt_bool{'i; length{'xs}}; occ2{'k; nth{'xs; 'i}}; bfalse}; x. bfalse} in bool }

(* lt_bool_pred as a conditional rewrite: usable under a binder without naming its variable. *)
interactive_rw lt_bool_pred_rw :
   ('k in nat) --> ('m in int) --> ('k <> 0) --> lt_bool{'k; 'm +@ 1} <--> lt_bool{'k -@ 1; 'm}

interactive nilN_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. namP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargN{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestN{'c}} } -->
   sequent { <H> >- all_list{'st; c. nilN{'c}} } -->
   sequent { <H> >- all_list{'st; c. effN{'c}} } -->
   sequent { <H> >- nilN{mk_bterm{'d; 'op; 'st}} }

interactive prestN_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. namP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargN{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestN{'c}} } -->
   sequent { <H> >- all_list{'st; c. nilN{'c}} } -->
   sequent { <H> >- all_list{'st; c. effN{'c}} } -->
   sequent { <H> >- prestN{mk_bterm{'d; 'op; 'st}} }

interactive pargN_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. namP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargN{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestN{'c}} } -->
   sequent { <H> >- all_list{'st; c. nilN{'c}} } -->
   sequent { <H> >- all_list{'st; c. effN{'c}} } -->
   sequent { <H> >- pargN{mk_bterm{'d; 'op; 'st}} }

interactive effN_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. namP{'c}} } -->
   sequent { <H> >- all_list{'st; c. pargN{'c}} } -->
   sequent { <H> >- all_list{'st; c. prestN{'c}} } -->
   sequent { <H> >- all_list{'st; c. nilN{'c}} } -->
   sequent { <H> >- all_list{'st; c. effN{'c}} } -->
   sequent { <H> >- effN{mk_bterm{'d; 'op; 'st}} }

(* The induction: all five motives at once (tc2r_tait's shape). *)
interactive tc2r_names_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- namP{'t} & pargN{'t} & prestN{'t} & nilN{'t} & effN{'t} }

(* O95 Y5 step 7: on a grammatical closed term, every name a typing reads is live in its context or at or above the counter. *)
interactive tc2r_names :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'e}} } -->
   sequent { <H> >- nmC{'m; 'n; 'dl; 'e} }

(* O95 Y5 step 8 (part 100): the live set of a store, distinct name lists, and the live set across each region operation. *)
define unfold_liveb : liveb{'s; 'k} <--> decide{lget{st_r{'s}; 'k}; m. btrue; x. bfalse}
define unfold_ldist : ldist{'l} <--> list_ind{'l; btrue; h, t, r. band{bnot{lmem{'h; 't}}; 'r}}

interactive liveb_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- liveb{'s; 'k} in bool }

interactive ldist_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- ldist{'l} in bool }

(* a live name is below the store's end *)
interactive live_rend :
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- liveb{'s; 'k} = btrue in bool } -->
   sequent { <H> >- 'k < rend{st_r{'s}} }

interactive liveb_alloc :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- 0 < 'n } -->
   sequent { <H> >- liveb{(append{zeros{rend{st_r{'s}}; 'n}; st_h{'s}}, (rend{st_r{'s}}, 'n) :: st_r{'s}); 'k} =
      bor{beq_int{rend{st_r{'s}}; 'k}; liveb{'s; 'k}} in bool }

interactive liveb_store :
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- liveb{('h, st_r{'s}); 'k} = liveb{'s; 'k} in bool }

interactive liveb_free :
   [wf] sequent { <H> >- 'h in Heap } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- liveb{('h, ldel{st_r{'s}; 'p}); 'k} = band{bnot{beq_int{'p; 'k}}; liveb{'s; 'k}} in bool }

(* O95 Y5 step 8 (part 101): ty_eq2 is equality on closed type terms (ty_eq_sound's L2 form), and the invariant. *)
interactive ty_eq2_sound :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{0} } -->
   sequent { <H> >- is_tyterm2{'a} = btrue in bool } -->
   sequent { <H> >- ty_eq2{'a; 'b} = btrue in bool } -->
   sequent { <H> >- 'a = 'b in BTerm{0} }

(* The preservation invariant: a closed grammatical term whose live list dl and a frame fr name EXACTLY the store's live
   regions (distinct), typed T at every counter at or above the store's end. *)
define unfold_inv2f : inv2f{'e; 's; 'T; 'dl; 'fr} <-->
   ((bdepth{'e} = 0 in int) & (litfix{lambda{z. 'z}; 'e} = btrue in bool) & "assert"{wfs2{2; 'e}} &
    (ldist{append{'dl; 'fr}} = btrue in bool) &
    (all k: int. liveb{'s; 'k} = lmem{'k; append{'dl; 'fr}} in bool) &
    (all n: int. (rend{st_r{'s}} <= 'n => tc2r{btrue; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit)))

interactive inv2f_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- inv2f{'e; 's; 'T; 'dl; 'fr} Type }

(* O95 Y5 step 8 (part 102): the if case. A typed if types both branches at its own type; a step of an if is a branch
   at the same store. *)
interactive tc2r_if_inv 'a :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; e_if{'a; 'e1; 'e2}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; 'e1} = inl{'T} in BTerm{0} + unit & tc2r{btrue; 'n; 'dl; 'e2} = inl{'T} in BTerm{0} + unit }

interactive step_if_inv 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(e_if{'a; 'e1; 'e2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- ('c1 = ('e1, 's) in BTerm{0} * Store) or ('c1 = ('e2, 's) in BTerm{0} * Store) }

interactive if_kids_lit 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; e_if{'a; 'e1; 'e2}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'e1} = btrue in bool & litfix{lambda{z. 'z}; 'e2} = btrue in bool }

interactive if_kids_wfs 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{2; e_if{'a; 'e1; 'e2}}} } -->
   sequent { <H> >- "assert"{wfs2{2; 'e1}} & "assert"{wfs2{2; 'e2}} }

(* THE if CASE of preservation: the same live list, the same frame, the same store. *)
interactive pres2_if 'a 'e1 'e2 's :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(e_if{'a; 'e1; 'e2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{e_if{'a; 'e1; 'e2}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- inv2f{fst{'c1}; snd{'c1}; 'T; 'dl; 'fr} }

(* O95 Y5 step 8 (part 103): a closed grammatical atom is no expression, no list cell, and (typed at every counter above
   some N) names nothing and is typed at EVERY counter: the value premises valR asks for. *)
interactive wfs0_expr_inr :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- "assert"{wfs2{0; 'v}} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit }

interactive wfs0_nlc :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{0; 'v}} } -->
   sequent { <H> >- nlc{'v} = btrue in bool }

interactive atom_nmf 'N 'ty :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{bfalse; 'n; nil; 'a} = inl{'ty} in BTerm{0} + unit) } -->
   sequent { <H> >- nmf{'a} }

interactive atom_alln 'N :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a} = btrue in bool } -->
   sequent { <H> >- nmf{'a} } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{bfalse; 'n; nil; 'a} = inl{'ty} in BTerm{0} + unit) } -->
   sequent { <H> >- all n: int. tc2r{bfalse; 'n; nil; 'a} = inl{'ty} in BTerm{0} + unit }

(* O95 Y5 step 8 (part 104): numerals are isNum2 (cvf's induction, ported), so every value interp returns is grammatical. *)
interactive isNum2_numz :
   sequent { <H> >- "assert"{isNum2{num_z}} }

interactive isNum2_b0 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{isNum2{'t}} } -->
   sequent { <H> >- "assert"{isNum2{num_b0{'t}}} }

interactive isNum2_b1 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{isNum2{'t}} } -->
   sequent { <H> >- "assert"{isNum2{num_b1{'t}}} }

interactive isNum2_neg :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{isNum2{'t}} } -->
   sequent { <H> >- "assert"{isNum2{num_neg{'t}}} }

interactive isNum2_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- isNum2{vencn{'n}} = btrue in bool }

interactive isNum2_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{isNum2{venc{'i}}} }

(* Numerals fix every literal name (they hold none): the same induction. *)
interactive litfix_numz :
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; num_z}} }

interactive litfix_b0 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 't}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; num_b0{'t}}} }

interactive litfix_b1 :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 't}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; num_b1{'t}}} }

interactive litfix_neg :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 't}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; num_neg{'t}}} }

interactive litfix_vencn :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- litfix{lambda{z. 'z}; vencn{'n}} = btrue in bool }

interactive litfix_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; venc{'i}}} }

(* O95 Y5 step 8 (part 105): what valR asks of a value, in one define, and the values interp returns carry it. *)
interactive tc2r_vencn :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; vencn{'m}} = inl{ty_int} in BTerm{0} + unit }

interactive tc2r_venc :
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; venc{'i}} = inl{ty_int} in BTerm{0} + unit }

interactive wfs2_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{wfs2{0; venc{'i}}} }

interactive tc2r_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; vbool{'b}} = inl{ty_bool} in BTerm{0} + unit }

interactive wfs2_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- "assert"{wfs2{0; vbool{'b}}} }

interactive litfix_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; vbool{'b}} = btrue in bool }

interactive occ2_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- occ2{'k; vbool{'b}} = bfalse in bool }

define unfold_valok : valok{'v; 'ty} <-->
   ((all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty} in BTerm{0} + unit) &
    (all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit) &
    (nlc{'v} = btrue in bool) & nmf{'v} & (litfix{lambda{z. 'z}; 'v} = btrue in bool) & "assert"{wfs2{0; 'v}})

interactive valok_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- valok{'v; 'ty} Type }

interactive valok_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- valok{venc{'i}; ty_int} }

interactive valok_vbool :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- valok{vbool{'b}; ty_bool} }

(* O95 Y5 step 8 (part 106): a prim's value carries valok at the type pty (pty1) gives it. *)
interactive interp_valok 'p 'v1 'v2 't1 't2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v2 in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- interp{'p; 'v1; 'v2} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- pty{'p; 't1; 't2} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- valok{'v; 'ty} }

interactive interp1_valok 'p 'v1 't1 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 'v1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- interp{'p; 'v1; 'v1} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- pty1{'p; 't1} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- valok{'v; 'ty} }

(* O95 Y5 step 8 (part 107): an atom that is its own value carries valok at its type; aeval2's value of any typed atom does. *)
interactive valok_atom 'N :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a} = btrue in bool } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{bfalse; 'n; nil; 'a} = inl{'ty} in BTerm{0} + unit) } -->
   sequent { <H> >- valok{'a; 'ty} }

(* a prim node's typing clause and its evaluation clause, read off the same kids, give its value valok at its type. *)
interactive prim_valok 'x 'y 'N :
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. inr{it}; d1, p, st1. dest_bterm{'y; l2, r2. inr{it}; d2, c1, as1.
      ifthenelse{is_same_op{'c1; cons_op}; decide{tc2r{bfalse; 'N; nil; hd{'as1}}; t1. dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1}; ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'N; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}; x. inr{it}}; inr{it}}}} =
      inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. inr{it}; d1, p, st1. dest_bterm{'y; l2, r2. inr{it}; d2, c1, as1.
      ifthenelse{is_same_op{'c1; cons_op}; decide{aeval{hd{'as1}}; v1. dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1}; ifthenelse{is_same_op{'c2; cons_op};
            decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}}; x. inr{it}}; inr{it}}}} =
      inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- valok{'v; 'ty} }

interactive aeval2_valok 'a 'N :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a} = btrue in bool } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{bfalse; 'n; nil; 'a} = inl{'ty} in BTerm{0} + unit) } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- valok{'v; 'ty} }

(* Part 108: wfs2 => litfix at the identity (wfs2_nmok's walk, litfix in nmok's place), so the litfix half of inv2f for
   subst{b; v} comes from wfs2_subst. Type and numeral leaves go through nlt (no tvar, cvar or capv node). *)
interactive nlt_litfix_laux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. (nlt{'c} = btrue in bool => litfix{lambda{z. 'z}; 'c} = btrue in bool)} =>
      ("assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
       "assert"{list_ind{map{x. litfix{lambda{z. 'z}; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}})) }

interactive nlt_litfix :
   sequent { <H> >- all t: BTerm. (nlt{'t} = btrue in bool => litfix{lambda{z. 'z}; 't} = btrue in bool) }

interactive isNum2_is_num :
   sequent { <H> >- all t: BTerm. ("assert"{isNum2{'t}} => is_num{'t} = btrue in bool) }

interactive nokids_litfix :
   [wf] sequent { <H> >- 'W in bool } -->
   sequent { <H> >- all c: BTerm. ("assert"{dest_bterm{'c; l, r. bfalse; d, p, s. band{beq_int{length{'s}; 0}; 'W}}} => "assert"{litfix{lambda{z. 'z}; 'c}}) }

interactive lf_nil :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- length{'st} = 0 in int } -->
   sequent { <H> >- "assert"{list_ind{map{x. litfix{lambda{z. 'z}; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} }

interactive lf_step :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; hd{'st}}} } -->
   sequent { <H> >- "assert"{list_ind{map{x. litfix{lambda{z. 'z}; 'x}; tl{'st}}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- "assert"{list_ind{map{x. litfix{lambda{z. 'z}; 'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} }

interactive lf_name :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- "assert"{isNum2{hd{'st}}} } -->
   sequent { <H> >- "assert"{list_ind{'st; bfalse; h, tl, r. ifthenelse{band{is_num{'h}; nvar{'h}}; beq_int{vdec{'h}; vdec{'h}}; bfalse}}} }

interactive lihd 'k :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- all_list{'st; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{litfix{lambda{z. 'z}; 'c}})} } -->
   sequent { <H> >- "assert"{wfs2{'k; hd{'st}}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; hd{'st}}} }

interactive litl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- 1 <= length{'st} } -->
   sequent { <H> >- all_list{'st; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{litfix{lambda{z. 'z}; 'c}})} } -->
   sequent { <H> >- all_list{tl{'st}; c. all k: int. ("assert"{wfs2{'k; 'c}} => "assert"{litfix{lambda{z. 'z}; 'c}})} }

interactive ty_litfix :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{is_tyterm2{'c}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'c}} }

interactive num_litfix :
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- "assert"{isNum2{'c}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'c}} }

(* wfs2 => litfix at the identity: a grammatical term has no type token and every name atom reads a var-free numeral. *)
interactive wfs2_litfix :
   sequent { <H> >- all x: BTerm. all k: int. ("assert"{wfs2{'k; 'x}} => "assert"{litfix{lambda{z. 'z}; 'x}}) }

(* O95 Y5 step 8 (part 109): the let-ret inversions. A step of let(ret a) substitutes a's value into the body at the same
   store; a typed let(ret a) types its body under a_cvar n (a names region k, the live list's only name a reaches) or under
   a_tvar ty (a names nothing, typed ty as an atom). *)
(* ret's name test reads the head of a one-element live list. *)
interactive hdi_wf_aux :
   sequent { <H> >- all l: list{int}. ("assert"{beq_int{length{'l}; 1}} => hd{'l} in int) }

interactive hdi_wf :
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- "assert"{beq_int{length{'dl}; 1}} } -->
   sequent { <H> >- hd{'dl} in int }

interactive ty_cap_bt :
   sequent { <H> >- ty_cap in BTerm }

interactive e_ret0_bt :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   sequent { <H> >- e_ret{'a} in BTerm{0} }

interactive step_letret_inv 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst v: BTerm{0}. (aeval2{'a} = inl{'v} in BTerm{0} + unit & 'c1 = (subst{'b; 'v}, 's) in BTerm{0} * Store) }

interactive tc2r_letret_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst t1: BTerm{0}. (tc2r{btrue; 'n +@ 1; lfilt2{e_ret{'a}; 'dl}; e_ret{'a}} = inl{'t1} in BTerm{0} + unit &
      ty_eq2{'t1; 'ty} = btrue in bool &
      ((ty_eq2{'t1; ty_cap} = btrue in bool &
          tc2r{btrue; 'n +@ 1; append{lfiltn2{e_ret{'a}; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit) or
       (ty_eq2{'t1; ty_cap} = bfalse in bool &
          tc2r{btrue; 'n +@ 1; lfiltn2{e_ret{'a}; 'dl}; subst{'b; a_tvar{'ty}}} = inl{'T} in BTerm{0} + unit))) }

(* A typed ret: a names the live list's only region (type cap), or names nothing and is typed as an atom at nil. *)
interactive tc2r_ret_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; e_ret{'a}} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- (exst k: int. (cn2{'a} = inl{'k} in int + unit & length{'dl} = 1 in int & hd{'dl} = 'k in int & 't = ty_cap in BTerm{0})) or
      (cn2{'a} = inr{it} in int + unit & length{'dl} = 0 in int & tc2r{bfalse; 'n; nil; 'a} = inl{'t} in BTerm{0} + unit) }

interactive letret_kids_lit 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a} = btrue in bool & litfix{lambda{z. 'z}; 'b} = btrue in bool }

interactive letret_kids_wfs :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} & "assert"{wfs2{0; 'a}} & "assert"{wfs2{2; 'b}} }

(* O95 Y5 step 8 (part 110): a closed grammatical atom typed at nil is never a capability (cap enters a type only through
   a name in the live list), so a let(ret a) whose a names nothing takes the non-cap branch. *)
interactive tecap_int :
   sequent { <H> >- ty_eq2{ty_int; ty_cap} = bfalse in bool }

interactive tecap_bool :
   sequent { <H> >- ty_eq2{ty_bool; ty_cap} = bfalse in bool }

interactive tecap_unit :
   sequent { <H> >- ty_eq2{ty_unit; ty_cap} = bfalse in bool }

interactive tecap_arrow :
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y in BTerm } -->
   sequent { <H> >- ty_eq2{ty_arrow{'x; 'y}; ty_cap} = bfalse in bool }

interactive pty_nocap 'p 't1 't2 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- pty{'p; 't1; 't2} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'ty; ty_cap} = bfalse in bool }

interactive pty1_nocap 'p 't1 :
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   sequent { <H> >- pty1{'p; 't1} = inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'ty; ty_cap} = bfalse in bool }

(* prim_valok's two premises, read for the result type only: a prim's type is int or bool. *)
interactive prim_nocap 'x 'y 'N 'v :
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. inr{it}; d1, p, st1. dest_bterm{'y; l2, r2. inr{it}; d2, c1, as1.
      ifthenelse{is_same_op{'c1; cons_op}; decide{tc2r{bfalse; 'N; nil; hd{'as1}}; t1. dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1}; ifthenelse{is_same_op{'c2; cons_op};
            decide{tc2r{bfalse; 'N; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}; x. inr{it}}; inr{it}}}} =
      inl{'ty} in BTerm{0} + unit } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. inr{it}; d1, p, st1. dest_bterm{'y; l2, r2. inr{it}; d2, c1, as1.
      ifthenelse{is_same_op{'c1; cons_op}; decide{aeval{hd{'as1}}; v1. dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1}; ifthenelse{is_same_op{'c2; cons_op};
            decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}}; x. inr{it}}; inr{it}}}} =
      inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'ty; ty_cap} = bfalse in bool }

interactive atom_nocap 'a 'n 'v :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; 'a} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'t; ty_cap} = bfalse in bool }

(* O95 Y5 step 8 (part 111): the name and list facts the let-ret cases read. A grammatical closed term typed at every counter
   from R up holds only names live in its context (tc2r_names at a counter above the name); a filter that keeps nothing drops
   nothing from its complement. *)
interactive typed_names 'R 'T :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in int } -->
   sequent { <H> >- "assert"{wfs2{2; 'e}} } -->
   sequent { <H> >- all n: int. ('R <= 'n => tc2r{btrue; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit) } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 'e}} => "assert"{lmem{'k; 'dl}}) }

interactive lfiltn2_nil_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. (length{lfilt2{'e; 'l}} = 0 in int => lfiltn2{'e; 'l} = 'l in list{int}) }

interactive lfiltn2_nil_len :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   sequent { <H> >- length{lfilt2{'e; 'l}} = 0 in int } -->
   sequent { <H> >- lfiltn2{'e; 'l} = 'l in list{int} }

(* O95 Y5 step 8 (part 112): the non-cap let-ret's typing at one counter, and a name of a prefix is a name of the list. *)
interactive lmem_appl_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'k; 'l}} => "assert"{lmem{'k; append{'l; 'fr}}}) }

interactive lmem_appl 'l :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- "assert"{lmem{'k; 'l}} } -->
   sequent { <H> >- "assert"{lmem{'k; append{'l; 'fr}}} }

(* A let(ret a) whose a names nothing: a filter that keeps nothing, a typed ty at the next counter, the body typed under
   a_tvar ty (tc2r_ret_inv's inr arm; atom_nocap rules out the cap branch; ty_eq2_sound makes t1 = ty). *)
interactive letret_nc_inv 'v :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- cn2{'a} = inr{it} in int + unit } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- length{lfilt2{e_ret{'a}; 'dl}} = 0 in int & tc2r{bfalse; 'n +@ 1; nil; 'a} = inl{'ty} in BTerm{0} + unit &
      tc2r{btrue; 'n +@ 1; lfiltn2{e_ret{'a}; 'dl}; subst{'b; a_tvar{'ty}}} = inl{'T} in BTerm{0} + unit }

(* O95 Y5 step 8 (part 113): the non-cap let-ret's value and body, at every counter above the store's end. *)
interactive occ2_letb 'ty 'a :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{occ2{'x; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} }

interactive letret_nc_val 'R 'dl 'b 'T 'a :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- cn2{'a} = inr{it} in int + unit } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a} = btrue in bool } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- all n: int. ('R <= 'n => tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit) } -->
   sequent { <H> >- valok{'v; 'ty} }

(* The non-cap let-ret's stepped body: valR at the next counter, at every counter from there up. *)
interactive letret_nc_body 'R 'a 'ty :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- cn2{'a} = inr{it} in int + unit } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a}} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- valok{'v; 'ty} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all x: int. ("assert"{occ2{'x; 'b}} => 'x < 'R +@ 1) } -->
   sequent { <H> >- all x: int. ("assert"{lmem{'x; 'dl}} => 'x < 'R +@ 1) } -->
   sequent { <H> >- tc2r{btrue; 'R; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all n2: int. ('R +@ 1 <= 'n2 => tc2r{btrue; 'n2; 'dl; subst{'b; 'v}} = inl{'T} in BTerm{0} + unit) }

interactive bt0_depth :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'t} = 0 in int }

(* O95 Y5 step 8 (part 114): THE NON-CAP let-ret CASE of preservation. a names nothing, so its value carries valR's premises
   (letret_nc_val), the body steps under it at the next counter (letret_nc_body) and shift0 brings the typing down to the store's
   end; the store, the live list and the frame are unchanged. *)
interactive pres2_letret_nc 'ty 'a 'b 's :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- cn2{'a} = inr{it} in int + unit } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- inv2f{fst{'c1}; snd{'c1}; 'T; 'dl; 'fr} }

(* O95 Y5 step 8 (part 115): canonical names. A literal name is a cvar/capv node over a numeral, and grammar and litfix read
   the numeral only through vdec, so a named atom need not BE capv{k} (num_b0{num_z} is 0 and is not venc 0). capcan says every
   name node's numeral is the canonical venc of its value, lifted to the node's depth (a name under d binders reads
   bind{d; venc k}: substitution keeps that shape); it rides beside inv2f as a side invariant (the 11-06 05:07 fork, arm A). *)
(* Canonical numerals, read structurally (any depth): the shapes venc produces. isCanN: z, b1 over a canonical natural,
   b0 over a canonical POSITIVE natural; isCan: those, or neg over a canonical positive natural. *)
define unfold_isZ : isZ{'t} <--> dest_bterm{'t; l, r. bfalse; d, o, s. is_same_op{'o; num_z_op}}

define unfold_isCanN : isCanN{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; num_z_op}; btrue;
      ifthenelse{is_same_op{'o; num_b1_op}; 'q hd{'s};
      ifthenelse{is_same_op{'o; num_b0_op}; band{'q hd{'s}; bnot{isZ{hd{'s}}}};
      bfalse}}}}}} 't

define unfold_isCan : isCan{'t} <-->
   dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; num_neg_op}; list_ind{'s; bfalse; h, tl, r. band{isCanN{'h}; bnot{isZ{'h}}}}; isCanN{'t}}}

define unfold_capcan : capcan{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}};
         list_ind{'st; bfalse; h, tl, r. isCan{'h}};
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive_rw isCanN_var :
   ('l in nat) --> ('r in nat) -->
   isCanN{var{'l; 'r}} <--> bfalse

interactive_rw isCanN_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   isCanN{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; num_z_op}; btrue;
      ifthenelse{is_same_op{'op; num_b1_op}; isCanN{hd{'st}};
      ifthenelse{is_same_op{'op; num_b0_op}; band{isCanN{hd{'st}}; bnot{isZ{hd{'st}}}};
      bfalse}}}

interactive_rw vdec_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   vdec{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; num_b0_op}; 2 *@ vdec{hd{'st}};
      ifthenelse{is_same_op{'op; num_b1_op}; (2 *@ vdec{hd{'st}}) +@ 1;
      ifthenelse{is_same_op{'op; num_neg_op}; (- vdec{hd{'st}});
      0}}}

interactive isZ_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isZ{'t} in bool }

interactive isCanN_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCanN{'t} in bool }

interactive isCanN_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCanN{'t} in bool }

interactive isCan_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCan{'t} in bool }

(* L1's unpack_s / unpack_s0 at list{BTerm}: a node's kid list at shape nil / [0]. *)
interactive bunpack_s 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (nil)) }

interactive bunpack_s0 'd :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'subs in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; 0 :: nil; 'subs} } -->
   sequent { <H> >- ('subs ~ (hd{'subs} :: nil)) & (hd{'subs} in BTerm) & ('d +@ 0 = bdepth{hd{'subs}} in int) }

(* vencn's two digit steps. *)
interactive vencn_b1 :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- vencn{(2 *@ 'n) +@ 1} = num_b1{vencn{'n}} in BTerm }

interactive vencn_b0 :
   [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- 1 <= 'n } -->
   sequent { <H> >- vencn{2 *@ 'n} = num_b0{vencn{'n}} in BTerm }

(* A closed canonical numeral IS venc of its value (vencn_unroll + shalf2_spec, on the numeral's structure). *)
interactive isCanN_nonneg :
   sequent { <H> >- all t: BTerm. ("assert"{isCanN{'t}} => 0 <= vdec{'t}) }

interactive isCanN_pos :
   sequent { <H> >- all t: BTerm. ("assert"{isCanN{'t}} => ("assert"{bnot{isZ{'t}}} => 1 <= vdec{'t})) }

interactive isCanN_vencn :
   sequent { <H> >- all t: BTerm. (bdepth{'t} = 0 in int => ("assert"{isCanN{'t}} => 't = vencn{vdec{'t}} in BTerm)) }

interactive isCan_venc :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "assert"{isCan{'t}} } -->
   sequent { <H> >- 't = venc{vdec{'t}} in BTerm }

(* Binding keeps canonical numerals (capcan's name branch reads isCan through binders). *)
interactive isZ_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isZ{bind{'m; 't}} = isZ{'t} in bool }

interactive isZ_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isZ{bind{'m; 't}} ~ isZ{'t} }

interactive isCanN_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCanN{bind{'m; 't}} = isCanN{'t} in bool }

interactive isCanN_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCanN{bind{'m; 't}} ~ isCanN{'t} }

interactive isCan_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCan{bind{'m; 't}} = isCan{'t} in bool }

interactive isCan_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCan{bind{'m; 't}} ~ isCan{'t} }

(* Instantiating outer binders keeps canonical numerals (a numeral holds no variable; isZ is read only on a canonical one,
   since a variable may instantiate to num_z). *)
interactive isZ_substl :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{isCanN{'x}} } -->
   sequent { <H> >- isZ{substl{'x; 's}} = isZ{'x} in bool }

interactive isCanN_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{isCanN{'x}} => "assert"{isCanN{substl{'x; 's}}})) }

interactive isCan_substl :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'s} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{isCan{'x}} } -->
   sequent { <H> >- "assert"{isCan{substl{'x; 's}}} }

interactive capcan_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- capcan{'t} in bool }

interactive capcan_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- capcan{'t} in bool }

(* A canonical named atom's value is the canonical capability itself. *)
interactive capcan_named 'k 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{capcan{'a}} } -->
   sequent { <H> >- cn2{'a} = inl{'k} in int + unit } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v = capv{'k} in BTerm{0} }

(* A canonical node's children are canonical (cvf_kids_aux / cvf_kids). *)
interactive capcan_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. capcan{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{capcan{'c}}}) }

interactive capcan_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. capcan{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{capcan{'c}}} }

(* capcan under binding and instantiation (the cvf family of virl2_sems, with the name branch read by isCan). *)
interactive isCan_bind1 :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- isCan{bind{x. 't}} ~ isCan{'t} }

define unfold_capcanB : capcanB{'c} <--> capcan{bind{x. 'c}} = capcan{'c} in bool

interactive capcanB_map_aux :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. capcanB{'c}} =>
      map{x. capcan{'x}; bind_list{'st}} = map{x. capcan{'x}; 'st} in list{bool}) }

interactive capcan_bind_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- capcanB{'t} }

interactive capcan_bind_sq :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- capcan{bind{x. 't}} ~ capcan{'t} }

interactive capcan_bindn :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- capcan{bind{'n; 't}} ~ capcan{'t} }

interactive capcan_substl_kids :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'s} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'s} <= bdepth{'c} => ("assert"{capcan{'c}} => capcan{substl{'c; 's}} = btrue in bool))} =>
      (all_list{'st; c. "assert"{capcan{'c}}} =>
      list_ind{map{x. capcan{'x}; map{y. substl{'y; 's}; 'st}}; btrue; h, tl, r. band{'h; 'r}} = btrue in bool)))) }

interactive capcan_substl_aux :
   [wf] sequent { <H> >- 's in list{BTerm{0}} } -->
   sequent { <H> >- all_list{'s; y. "assert"{capcan{'y}}} } -->
   sequent { <H> >- all x: BTerm. (length{'s} <= bdepth{'x} => ("assert"{capcan{'x}} => capcan{substl{'x; 's}} = btrue in bool)) }

interactive capcan_subst :
   [wf] sequent { <H> >- 't in BTerm } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- 1 <= bdepth{'t} } -->
   sequent { <H> >- "assert"{capcan{'t}} } -->
   sequent { <H> >- "assert"{capcan{'v}} } -->
   sequent { <H> >- capcan{subst{'t; 'v}} = btrue in bool }

(* The encoder's numerals are canonical, so a capability value capv{k} is (part 118, the values' capcan). *)
interactive isCanN_vencn_c :
   sequent { <H> >- all n: nat. ("assert"{isCanN{vencn{'n}}} & (1 <= 'n => isZ{vencn{'n}} = bfalse in bool)) }

interactive isCanN_isCan :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{isCanN{'t}} } -->
   sequent { <H> >- "assert"{isCan{'t}} }

interactive isCan_venc_c :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{isCan{venc{'i}}} }

interactive capcan_capv :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- capcan{capv{'k}} = btrue in bool }


(* The cap let-ret's live list is a permutation of dl: dl' = lfiltn2{e; dl} @ lfilt2{e; dl}. Membership and distinctness,
   with any frame appended, do not see the order. *)
interactive_rw lmem_nil2 : lmem{'k; nil} <--> bfalse
interactive_rw lmem_cons2 : lmem{'k; 'h :: 't} <--> bor{beq_int{'h; 'k}; lmem{'k; 't}}
interactive_rw ldist_nil2 : ldist{nil} <--> btrue
interactive_rw ldist_cons2 : ldist{'h :: 't} <--> band{bnot{lmem{'h; 't}}; ldist{'t}}
interactive_rw lfilt2_nil2 : lfilt2{'e; nil} <--> nil
interactive_rw lfiltn2_nil2 : lfiltn2{'e; nil} <--> nil

interactive lmem_app_aux :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'b in list{int} } -->
   sequent { <H> >- all a: list{int}. lmem{'x; append{'a; 'b}} = bor{lmem{'x; 'a}; lmem{'x; 'b}} in bool }

interactive ldist_mid_aux :
   [wf] sequent { <H> >- 'h in int } -->
   [wf] sequent { <H> >- 'b in list{int} } -->
   sequent { <H> >- all a: list{int}. ldist{append{'a; 'h :: 'b}} = ldist{'h :: append{'a; 'b}} in bool }

interactive append_assoc2 :
   [wf] sequent { <H> >- 'b in list{int} } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- all a: list{int}. append{append{'a; 'b}; 'c} = append{'a; append{'b; 'c}} in list{int} }

interactive lperm_mem_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. lmem{'x; append{lfiltn2{'e; 'l}; lfilt2{'e; 'l}}} = lmem{'x; 'l} in bool }

interactive lperm_dist_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. all fr: list{int}. ldist{append{append{lfiltn2{'e; 'l}; lfilt2{'e; 'l}}; 'fr}} = ldist{append{'l; 'fr}} in bool }


(* O95 Y5 step 8 (part 118c): the CAP let-ret. A let(ret a) whose a names k: the ret's filter is exactly [k], and the body
   is typed at the next counter under the placeholder a_cvar n with n appended to the rest of the live list
   (tc2r_ret_inv's named arm; t1 = cap selects the cap branch). *)
interactive letret_c_inv 'k 'ty :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- cn2{'a} = inl{'k} in int + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- lfilt2{e_ret{'a}; 'dl} = 'k :: nil in list{int} &
      tc2r{btrue; 'n +@ 1; append{lfiltn2{e_ret{'a}; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit }


(* part 118d: the cap let-ret's name facts. A name kept by lfiltn2 does not occur in the filter's term; a named ret
   mentions its name. *)
interactive lfiltn2_nocc_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfiltn2{'e; 'l}}} => "assert"{bnot{occ2{'x; 'e}}}) }

interactive lfilt2_mem_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfilt2{'e; 'l}}} => "assert"{lmem{'x; 'l}}) }

interactive lfilt2_occ_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfilt2{'e; 'l}}} => "assert"{occ2{'x; 'e}}) }

(* A literal name of a body survives instantiating its binder by the placeholder (occ2_inst1 at tau = nil). *)
interactive occ2_subst_cvar :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- 1 <= bdepth{'b} } -->
   sequent { <H> >- "assert"{wfs2{2; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; subst{'b; a_cvar{'n}}}} }


interactive lfiltn2_mem_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'x; lfiltn2{'e; 'l}}} => "assert"{lmem{'x; 'l}}) }

interactive wfs2_acvar :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{wfs2{0; a_cvar{'k}}} }

(* part 118e: the cap let-ret's body at the store's end and above. storeR at n = R (the let's own counter) moves the body
   from the placeholder a_cvar R to the region capv k it names, with k moved to the end of the live list. *)
interactive letret_c_body 'R 'a 'ty 'k :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- cn2{'a} = inl{'k} in int + unit } -->
   sequent { <H> >- bdepth{'b} = 1 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- "assert"{wfs2{2; 'b}} } -->
   sequent { <H> >- tc2r{btrue; 'R; 'dl; mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all j: int. ("assert"{lmem{'j; 'dl}} => 'j < 'R) } -->
   sequent { <H> >- all j: int. ("assert"{occ2{'j; 'b}} => 'j < 'R) } -->
   sequent { <H> >- all n2: int. ('R <= 'n2 => tc2r{btrue; 'n2; append{lfiltn2{e_ret{'a}; 'dl}; 'k :: nil}; subst{'b; capv{'k}}} = inl{'T} in BTerm{0} + unit) }


(* part 118f: the cap let-ret's kids are canonical (letret_kids_lit's unfold, read by capcan). *)
interactive letret_kids_capcan 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{capcan{'a}} & "assert"{capcan{'b}} }

(* The cap let-ret's value: a canonical named atom evaluates to the capability it names, and the stepped body stays
   canonical (capcan_subst at capv k). *)
interactive letret_c_val 'ty 'k 'a :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- cn2{'a} = inl{'k} in int + unit } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   sequent { <H> >- 'v = capv{'k} in BTerm{0} & capcan{subst{'b; capv{'k}}} = btrue in bool }

(* part 118g: a capability value is a grammatical atom (wfs2_acvar at capv). *)
interactive wfs2_capv :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- "assert"{wfs2{0; capv{'k}}} }

(* O95 Y5 step 8 (part 118g): THE CAP let-ret CASE of preservation. a names k (cn2), so its value is capv k (letret_c_val)
   and the body, typed under the placeholder at the let's counter, moves to capv k with k at the END of the live list
   (letret_c_body, storeR at n = rend). The store and the frame are unchanged; the live list is permuted
   (lfiltn2 @ [k] = lfiltn2 @ lfilt2, lperm_mem_aux / lperm_dist_aux), and canonical names survive the step. *)
interactive pres2_letret_c 'ty 'a 'b 's 'k 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- cn2{'a} = inl{'k} in int + unit } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* O95 Y5 step 8 (part 118h): THE let-ret CASE of preservation, both arms (cn2_cases): a names a region (pres2_letret_c)
   or nothing (pres2_letret_nc, the live list unchanged). *)
interactive pres2_letret 'ty 'a 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} }

(* O95 Y5 step 8 (part 119): THE app CASE. A step of app(a1, a2) evaluates both atoms and applies the closure, at the same
   store (step2_app). *)
interactive step_app_inv :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(e_app{'a1; 'a2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst f: BTerm{0}. exst v: BTerm{0}. exst e1: BTerm{0}. (aeval2{'a1} = inl{'f} in BTerm{0} + unit &
      aeval2{'a2} = inl{'v} in BTerm{0} + unit & app_val{'f; 'v} = inl{'e1} in BTerm{0} + unit & 'c1 = ('e1, 's) in BTerm{0} * Store) }

(* A typed app is typed with an EMPTY live list, its function atom at an arrow its argument's type matches. *)
interactive tc2r_app_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; e_app{'a1; 'a2}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- length{'dl} = 0 in int & exst tfn: BTerm{0}. exst targ: BTerm{0}. (tc2r{bfalse; 'n; nil; 'a1} = inl{'tfn} in BTerm{0} + unit &
      tc2r{bfalse; 'n; nil; 'a2} = inl{'targ} in BTerm{0} + unit & tc_arrow2{'tfn; 'targ} = inl{'T} in BTerm + unit) }

(* part 119b: canonical forms for application. A closure applies only if it is a lam or a fix node; its result is the body
   instantiated (app_val's two arms). *)
interactive app_val_cases :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   sequent { <H> >- app_val{'f; 'v} = inl{'e1} in BTerm{0} + unit } -->
   sequent { <H> >- (exst ty: BTerm{0}. exst b: BTerm{1}. ('f = mk_term{lam_op; 'ty :: 'b :: nil} in BTerm{0} & 'e1 = subst{'b; 'v} in BTerm{0})) or
      (exst ty1: BTerm{0}. exst ty2: BTerm{0}. exst b: BTerm{2}. ('f = mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil} in BTerm{0} &
         'e1 = subst{subst{'b; 'f}; 'v} in BTerm{0})) }

(* part 119c: a typed lam atom is an arrow from its parameter type to its body's type (tc2r's lam clause), and tc_arrow2
   at an arrow checks the argument and returns the result. *)
interactive tc2r_lam_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'tf in BTerm{0} } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; mk_term{lam_op; 'ty :: 'b :: nil}} = inl{'tf} in BTerm{0} + unit } -->
   sequent { <H> >- exst t2: BTerm{0}. (tc2r{btrue; 'n; nil; subst{'b; a_tvar{'ty}}} = inl{'t2} in BTerm{0} + unit &
      'tf = ty_arrow{'ty; 't2} in BTerm{0}) }

interactive tc_arrow2_arrow :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 't2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc_arrow2{ty_arrow{'ty; 't2}; 'targ} = inl{'T} in BTerm + unit } -->
   sequent { <H> >- ty_eq2{'ty; 'targ} = btrue in bool & 'T = 't2 in BTerm{0} }

(* part 119d: a lam's kids (letret_kids_lit / _wfs, occ2_letb at lam_op). *)
interactive occ2_lamb 'ty :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{occ2{'x; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; mk_term{lam_op; 'ty :: 'b :: nil}}} }

interactive lam_kids_lit 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{lam_op; 'ty :: 'b :: nil}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool }

interactive lam_kids_wfs :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{wfs2{0; mk_term{lam_op; 'ty :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} & "assert"{wfs2{2; 'b}} }

(* part 119e: THE lam CLOSURE. A typed lam applied to a value of its argument type: the instantiated body is typed at the
   arrow's result at every counter (tc2r_lam_inv + tc_arrow2_arrow, then valR at the same counter). *)
interactive app_lam_typed 'ty 'b 'tf 'targ :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'tf in BTerm{0} } -->
   sequent { <H> >- valok{mk_term{lam_op; 'ty :: 'b :: nil}; 'tf} } -->
   sequent { <H> >- valok{'v; 'targ} } -->
   sequent { <H> >- tc_arrow2{'tf; 'targ} = inl{'T} in BTerm + unit } -->
   sequent { <H> >- all n2: int. tc2r{btrue; 'n2; nil; subst{'b; 'v}} = inl{'T} in BTerm{0} + unit }

(* part 119f: valR at TWO binders (the fix closure: its body takes the closure itself, then the argument). rsubP at
   tau = [inl ty1; inl ty2], s = [f; v]; substl over two values is the nested subst. *)
interactive valR2 :
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'b} = 2 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; 'b}} => 'a < 'n) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => 'a < 'n) } -->
   sequent { <H> >- 'n <= 'n2 } -->
   sequent { <H> >- all n: int. tc2r{bfalse; 'n; nil; 'f} = inl{'ty1} in BTerm{0} + unit } -->
   sequent { <H> >- all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'f} = inr{it} in BTerm{0} + unit } -->
   sequent { <H> >- nlc{'f} = btrue in bool } -->
   sequent { <H> >- nmf{'f} } -->
   sequent { <H> >- nlt{'ty1} = btrue in bool } -->
   sequent { <H> >- all n: int. tc2r{bfalse; 'n; nil; 'v} = inl{'ty2} in BTerm{0} + unit } -->
   sequent { <H> >- all n: int. all dl: list{int}. tc2r{btrue; 'n; 'dl; 'v} = inr{it} in BTerm{0} + unit } -->
   sequent { <H> >- nlc{'v} = btrue in bool } -->
   sequent { <H> >- nmf{'v} } -->
   sequent { <H> >- nlt{'ty2} = btrue in bool } -->
   sequent { <H> >- tc2r{'m; 'n2; 'dl; subst{subst{'b; 'f}; 'v}} ~ tc2r{'m; 'n; 'dl; subst{subst{'b; a_tvar{'ty1}}; a_tvar{'ty2}}} }

(* part 119g: THE fix CLOSURE. A typed fix atom is the arrow it declares, its body (under itself, then the argument) typed
   at the declared result; applied, the doubly instantiated body is typed at the arrow's result (valR2). *)
interactive tc2r_fix_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{2} } -->
   [wf] sequent { <H> >- 'tf in BTerm{0} } -->
   sequent { <H> >- tc2r{bfalse; 'n; nil; mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}} = inl{'tf} in BTerm{0} + unit } -->
   sequent { <H> >- exst t2: BTerm{0}. (tc2r{btrue; 'n; nil; subst{subst{'b; a_tvar{ty_arrow{'ty1; 'ty2}}}; a_tvar{'ty1}}} = inl{'t2} in BTerm{0} + unit &
      ty_eq2{'t2; 'ty2} = btrue in bool & 'tf = ty_arrow{'ty1; 'ty2} in BTerm{0}) }

interactive occ2_fixb 'ty1 'ty2 :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{2} } -->
   sequent { <H> >- "assert"{occ2{'x; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}}} }

interactive fix_kids_lit 'ty1 'ty2 :
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{2} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool }

interactive app_fix_typed 'ty1 'ty2 'b 'tf 'targ :
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{2} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'targ in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'tf in BTerm{0} } -->
   sequent { <H> >- valok{mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}; 'tf} } -->
   sequent { <H> >- valok{'v; 'targ} } -->
   sequent { <H> >- tc_arrow2{'tf; 'targ} = inl{'T} in BTerm + unit } -->
   sequent { <H> >- all n2: int. tc2r{btrue; 'n2; nil; subst{subst{'b; mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}}; 'v}} = inl{'T} in BTerm{0} + unit }

(* part 119h: the app case's small facts. An empty int list is nil; app's kids (occ2_letb / letret_kids_* at app_op);
   a fix's body is grammatical. *)
interactive len0_nil_int_aux :
   sequent { <H> >- all l: list{int}. (length{'l} = 0 in int => 'l = nil in list{int}) }

interactive occ2_app1 'a2 :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   sequent { <H> >- "assert"{occ2{'x; 'a1}} } -->
   sequent { <H> >- "assert"{occ2{'x; e_app{'a1; 'a2}}} }

interactive occ2_app2 'a1 :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   sequent { <H> >- "assert"{occ2{'x; 'a2}} } -->
   sequent { <H> >- "assert"{occ2{'x; e_app{'a1; 'a2}}} }

interactive app_kids_lit :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; e_app{'a1; 'a2}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'a1} = btrue in bool & litfix{lambda{z. 'z}; 'a2} = btrue in bool }

interactive app_kids_wfs :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{2; e_app{'a1; 'a2}}} } -->
   sequent { <H> >- "assert"{wfs2{0; 'a1}} & "assert"{wfs2{0; 'a2}} }

interactive fix_kids_wfs 'ty1 'ty2 :
   [wf] sequent { <H> >- 'ty1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'ty2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{2} } -->
   sequent { <H> >- "assert"{wfs2{0; mk_term{fix_op; 'ty1 :: 'ty2 :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{wfs2{2; 'b}} }

(* O95 Y5 step 8 (part 119i): THE app CASE of preservation. The atoms name nothing (the app is typed with an empty live
   list), so both values are valok at their atom types (shift0, aeval2_valok); the closure is a lam or a fix
   (app_val_cases) and its instantiated body is typed at T at every counter (app_lam_typed / app_fix_typed). The store,
   the live list and the frame are unchanged. *)
interactive pres2_app 'a1 'a2 's 'dl :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(e_app{'a1; 'a2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{e_app{'a1; 'a2}; 's; 'T; 'dl; 'fr} } -->
   [wf] sequent { <H> >- e_app{'a1; 'a2} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} }

(* part 120a: L1's union_split / union_cases at any left type A (argev's list, effop's pair). *)
interactive union_split_t 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   sequent { <H> >- (exst t: 'A. 'x = inl{'t} in 'A + unit) or (exst u: unit. 'x = inr{'u} in 'A + unit) }

interactive union_cases_t 'x 'A :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   [main] sequent { <H>; du: 'A; 'x = inl{'du} in 'A + unit >- 'C } -->
   [main] sequent { <H>; dv: unit; 'x = inr{'dv} in 'A + unit >- 'C } -->
   sequent { <H> >- 'C }

(* part 120a1: L1's res_sq / dec_cases at argev's list and effop's pair, result (BTerm{0} * Store) + unit (the step's type):
   cases a decide WITHOUT rewriting the step, so no wf goal over the decide's family arises. *)
interactive res_sq_l0 :
   sequent { <H> >- 'x = 'y in list{BTerm{0}} + unit } -->
   sequent { <H> >- 'x ~ 'y }

interactive res_sq_rs :
   sequent { <H> >- 'x = 'y in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- 'x ~ 'y }

interactive decl0_cases 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in list{BTerm{0}} + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; dvs: list{BTerm{0}}; 'x = inl{'dvs} in list{BTerm{0}} + unit;
      'F['dvs] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive decrs_cases 'x 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'x in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; drs: BTerm{0} * Store; 'x = inl{'drs} in (BTerm{0} * Store) + unit;
      'F['drs] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* O95 Y5 step 8 (part 120): THE EFFECT CASES. A step of eff(o, al, b) evaluates the argument list and runs the operation,
   instantiating the body at its result value under the new store. *)
interactive step_eff_inv 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst vs: list{BTerm{0}}. exst rs: BTerm{0} * Store. (argev{'al} = inl{'vs} in list{BTerm{0}} + unit &
      effop{'o; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit & 'c1 = (subst{'b; fst{'rs}}, snd{'rs}) in BTerm{0} * Store) }

(* part 120b: the arity matches inverted (effop's l1of / l2of / l3of), as elimination rules with a bind: a list case at BTerm{0}
   and a squiggle rewrite, so no wf goal over the family arises. *)
interactive list_cases_b0 'l :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   [main] sequent { <H>; 'l = nil in list{BTerm{0}} >- 'C } -->
   [main] sequent { <H>; hx: BTerm{0}; tx: list{BTerm{0}}; 'l = cons{'hx; 'tx} in list{BTerm{0}} >- 'C } -->
   sequent { <H> >- 'C }

interactive res_sq_lb0 :
   sequent { <H> >- 'x = 'y in list{BTerm{0}} } -->
   sequent { <H> >- 'x ~ 'y }

interactive l1of_inv 'vs 'R bind{a. 'F['a]} :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   sequent { <H> >- l1of{'vs; a. 'F['a]} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; ha: BTerm{0}; 'vs = cons{'ha; nil} in list{BTerm{0}};
      'F['ha] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive l2of_inv 'vs 'R bind{a, b. 'F['a; 'b]} :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   sequent { <H> >- l2of{'vs; a, b. 'F['a; 'b]} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; ha: BTerm{0}; hb: BTerm{0}; 'vs = cons{'ha; cons{'hb; nil}} in list{BTerm{0}};
      'F['ha; 'hb] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive l3of_inv 'vs 'R bind{a, b, c. 'F['a; 'b; 'c]} :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   sequent { <H> >- l3of{'vs; a, b, c. 'F['a; 'b; 'c]} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; ha: BTerm{0}; hb: BTerm{0}; hc: BTerm{0}; 'vs = cons{'ha; cons{'hb; cons{'hc; nil}}} in list{BTerm{0}};
      'F['ha; 'hb; 'hc] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

(* part 120c: a decide cased at any sqsimple left type (st_alloc's int * Store, capbase's int), result the step's type;
   then alloc's effop inverted: one numeral argument, st_alloc succeeded, the result value is the new region's capv. *)
interactive dec_cases_sq 'x 'A 'R bind{t. 'F['t]} :
   [wf] sequent { <H> >- 'A Type } -->
   [wf] sequent { <H> >- sqsimple{'A + unit} } -->
   [wf] sequent { <H> >- 'x in 'A + unit } -->
   sequent { <H> >- decide{'x; t. 'F['t]; z. inr{it}} = inl{'R} in (BTerm{0} * Store) + unit } -->
   [main] sequent { <H>; dd: 'A; 'x = inl{'dd} in 'A + unit; 'F['dd] = inl{'R} in (BTerm{0} * Store) + unit >- 'C } -->
   sequent { <H> >- 'C }

interactive effop_alloc_inv :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * Store } -->
   sequent { <H> >- effop{alloc_op; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst n: BTerm{0}. exst r: int * Store. ('vs = cons{'n; nil} in list{BTerm{0}} & "assert"{is_num{'n}} &
      st_alloc{vdec{'n}; 's} = inl{'r} in (int * Store) + unit & 'rs = (capv{fst{'r}}, snd{'r}) in BTerm{0} * Store) }

(* part 120d: load / store / free's effop inverted: the arity, the guard, the capability's base, the store operation. *)
interactive effop_load_inv :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * Store } -->
   sequent { <H> >- effop{load_op; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst c: BTerm{0}. exst i: BTerm{0}. exst p: int. exst r: int * Store. ('vs = cons{'c; cons{'i; nil}} in list{BTerm{0}} &
      "assert"{is_num{'i}} & capbase{'c} = inl{'p} in int + unit & st_load{'p; vdec{'i}; 's} = inl{'r} in (int * Store) + unit &
      'rs = (venc{fst{'r}}, snd{'r}) in BTerm{0} * Store) }

interactive effop_store_inv :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * Store } -->
   sequent { <H> >- effop{store_op; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst c: BTerm{0}. exst i: BTerm{0}. exst v: BTerm{0}. exst p: int. exst r: int * Store.
      ('vs = cons{'c; cons{'i; cons{'v; nil}}} in list{BTerm{0}} & "assert"{band{is_num{'i}; is_num{'v}}} &
      capbase{'c} = inl{'p} in int + unit & st_store{'p; vdec{'i}; vdec{'v}; 's} = inl{'r} in (int * Store) + unit &
      'rs = (capv{fst{'r}}, snd{'r}) in BTerm{0} * Store) }

interactive effop_free_inv :
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * Store } -->
   sequent { <H> >- effop{free_op; 'vs; 's} = inl{'rs} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst c: BTerm{0}. exst p: int. exst r: int * Store. ('vs = cons{'c; nil} in list{BTerm{0}} &
      capbase{'c} = inl{'p} in int + unit & st_free{'p; 's} = inl{'r} in (int * Store) + unit &
      'rs = (a_unit, snd{'r}) in BTerm{0} * Store) }

(* part 120e: an argument list of a known length has that shape (the typing's length tests, named; elimination rules so the
   names come from the rule). *)
interactive len0_b0 :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- length{'l} = 0 in int } -->
   sequent { <H> >- 'l = nil in list{BTerm{0}} }

interactive len1_b0 'l :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- length{'l} = 1 in int } -->
   [main] sequent { <H>; x: BTerm{0}; 'l = cons{'x; nil} in list{BTerm{0}} >- 'C } -->
   sequent { <H> >- 'C }

interactive len2_b0 'l :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- length{'l} = 2 in int } -->
   [main] sequent { <H>; x: BTerm{0}; y: BTerm{0}; 'l = cons{'x; cons{'y; nil}} in list{BTerm{0}} >- 'C } -->
   sequent { <H> >- 'C }

interactive len3_b0 'l :
   [wf] sequent { <H> >- 'l in list{BTerm{0}} } -->
   sequent { <H> >- length{'l} = 3 in int } -->
   [main] sequent { <H>; x: BTerm{0}; y: BTerm{0}; z: BTerm{0}; 'l = cons{'x; cons{'y; cons{'z; nil}}} in list{BTerm{0}} >- 'C } -->
   sequent { <H> >- 'C }

(* part 120f: alloc's typing inverted: one int-typed atom, the declared type cap, the body typed at n + 1 with the fresh name n
   live at the end of dl. *)
interactive tc2r_alloc_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst xa: BTerm{0}. exst tv: BTerm{0}. (Virl2_typing!argl{'al} = inl{cons{'xa; nil}} in list{BTerm} + unit &
      "assert"{ty_eq2{'ty; ty_cap}} & tc2r{bfalse; 'n; nil; 'xa} = inl{'tv} in BTerm{0} + unit & "assert"{ty_eq2{'tv; ty_int}} &
      tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit) }


(* part 120g: load / store / free's typing inverted (tc2r_alloc_inv's recipe + the capability name by cn2_cases). *)
interactive ty_unit_bt :
   sequent { <H> >- ty_unit in BTerm }

interactive tc2r_load_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst xc: BTerm{0}. exst xi: BTerm{0}. exst kc: int. exst tvi: BTerm{0}.
      (Virl2_typing!argl{'al} = inl{cons{'xc; cons{'xi; nil}}} in list{BTerm} + unit & "assert"{ty_eq2{'ty; ty_int}} &
      cn2{'xc} = inl{'kc} in int + unit & "assert"{lmem{'kc; 'dl}} & tc2r{bfalse; 'n; nil; 'xi} = inl{'tvi} in BTerm{0} + unit &
      "assert"{ty_eq2{'tvi; ty_int}} & tc2r{btrue; 'n +@ 1; 'dl; subst{'b; a_tvar{ty_int}}} = inl{'T} in BTerm{0} + unit) }

interactive tc2r_store_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{eff_op; 'ty :: mk_term{store_op; nil} :: 'al :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst xc: BTerm{0}. exst xi: BTerm{0}. exst xv: BTerm{0}. exst kc: int. exst tvi: BTerm{0}. exst tvv: BTerm{0}.
      (Virl2_typing!argl{'al} = inl{cons{'xc; cons{'xi; cons{'xv; nil}}}} in list{BTerm} + unit & "assert"{ty_eq2{'ty; ty_cap}} &
      cn2{'xc} = inl{'kc} in int + unit & "assert"{lmem{'kc; 'dl}} & tc2r{bfalse; 'n; nil; 'xi} = inl{'tvi} in BTerm{0} + unit &
      tc2r{bfalse; 'n; nil; 'xv} = inl{'tvv} in BTerm{0} + unit & "assert"{band{ty_eq2{'tvi; ty_int}; ty_eq2{'tvv; ty_int}}} &
      tc2r{btrue; 'n +@ 1; append{lrem{'kc; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit) }

interactive tc2r_free_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{eff_op; 'ty :: mk_term{free_op; nil} :: 'al :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst xc: BTerm{0}. exst kc: int. (Virl2_typing!argl{'al} = inl{cons{'xc; nil}} in list{BTerm} + unit &
      "assert"{ty_eq2{'ty; ty_unit}} & cn2{'xc} = inl{'kc} in int + unit & "assert"{lmem{'kc; 'dl}} &
      tc2r{btrue; 'n +@ 1; lrem{'kc; 'dl}; subst{'b; a_tvar{ty_unit}}} = inl{'T} in BTerm{0} + unit) }

(* part 120h: an effect node's kids (wfs2 and occ2), at any operator o. *)
interactive eff_kids_wfs 'o :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} & "assert"{wfs2{1; 'al}} & "assert"{wfs2{2; 'b}} }

interactive occ2_effb 'ty 'o 'al :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- mk_term{'o; nil} in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{occ2{'x; 'b}} } -->
   sequent { <H> >- "assert"{occ2{'x; mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}}} }

(* part 120i: what a successful alloc did to the store: the size was positive, the new region is named rend, the live set gained
   exactly that name, and rend grew past it. *)
interactive st_alloc_facts :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'r in int * Store } -->
   sequent { <H> >- st_alloc{'n; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- 0 < 'n & fst{'r} = rend{st_r{'s}} in int &
      (all k: int. liveb{snd{'r}; 'k} = bor{beq_int{rend{st_r{'s}}; 'k}; liveb{'s; 'k}} in bool) & rend{st_r{'s}} < rend{st_r{snd{'r}}} }

(* part 120j: the live-set algebra of a fresh name appended to dl, and the fresh name rend is not live. *)
interactive bor_snoc_perm :
   sequent { <H> >- all x: bool. all y: bool. all z: bool. bor{bor{'x; bor{'y; bfalse}}; 'z} = bor{'y; bor{'x; 'z}} in bool }

interactive liveb_rend_false :
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- liveb{'s; rend{st_r{'s}}} = bfalse in bool }

(* part 120k: THE alloc CASE of preservation. The new region is named R = rend; dl gains R at its end; the body, typed at
   R + 1 under a_cvar R, is typed under capv R at every counter past the new store's rend (allocR). *)
interactive pres2_alloc 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} }

(* part 121a: what a successful load did to the store: nothing (st_load returns the store it was given). *)
interactive st_load_facts 'p 'i :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'r in int * Store } -->
   sequent { <H> >- st_load{'p; 'i; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- snd{'r} = 's in Store }

(* part 121b: load's stepped body: valR at the next counter (the placeholder a_tvar ty_int becomes the loaded numeral venc x),
   at every counter from there up (letret_nc_body's recipe). *)
interactive load_body 'R 'x :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- nlt{ty_int} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all j: int. ("assert"{occ2{'j; 'b}} => 'j < 'R +@ 1) } -->
   sequent { <H> >- all j: int. ("assert"{lmem{'j; 'dl}} => 'j < 'R +@ 1) } -->
   sequent { <H> >- tc2r{btrue; 'R +@ 1; 'dl; subst{'b; a_tvar{ty_int}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all n2: int. ('R +@ 1 <= 'n2 => tc2r{btrue; 'n2; 'dl; subst{'b; venc{'x}}} = inl{'T} in BTerm{0} + unit) }

(* part 121c: THE load CASE of preservation. The store, the live list and the frame are unchanged; the body, typed at R + 1
   under a_tvar ty_int, is typed under the loaded numeral at every counter past R + 1 (load_body), and shift0 brings it down
   to the store's end R. *)
interactive pres2_load 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} }

(* part 122a: an argument list's head value is its head atom's value (argl and argev read the same cons node; one level). *)
interactive argev_hd 'al 'xs 'vs :
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   sequent { <H> >- Virl2_typing!argl{'al} = inl{cons{'x; 'xs}} in list{BTerm} + unit } -->
   sequent { <H> >- argev{'al} = inl{cons{'v; 'vs}} in list{BTerm{0}} + unit } -->
   sequent { <H> >- aeval2{'x} = inl{'v} in BTerm{0} + unit }

(* part 122b: an effect node's argument list and body are canonical when the node is (letret_kids_capcan's unfold). *)
interactive eff_kids_capcan 'ty 'o :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- mk_term{'o; nil} in BTerm } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{capcan{'al}} & "assert"{capcan{'b}} }

(* part 122c: a canonical argument list's head atom is canonical (argev_hd's scaffold, then capcan_kids at index 0). *)
interactive argl_hd_capcan 'al 'xs :
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   sequent { <H> >- Virl2_typing!argl{'al} = inl{cons{'x; 'xs}} in list{BTerm} + unit } -->
   sequent { <H> >- "assert"{capcan{'al}} } -->
   sequent { <H> >- "assert"{capcan{'x}} }

(* part 123a: lrem's list facts, for the store case's permuted live list lrem{kc; dl} @ [kc] (gen_lp.py's induction recipe). *)
interactive lrem_self_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all l: list{int}. lmem{'k; lrem{'k; 'l}} = bfalse in bool }

interactive lrem_other_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- beq_int{'k; 'x} = bfalse in bool } -->
   sequent { <H> >- all l: list{int}. lmem{'x; lrem{'k; 'l}} = lmem{'x; 'l} in bool }

interactive ldist_fr_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all l: list{int}. all fr: list{int}. ("assert"{ldist{append{'l; 'fr}}} => ("assert"{lmem{'k; 'l}} => lmem{'k; 'fr} = bfalse in bool)) }

interactive lrem_dist_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all l: list{int}. all fr: list{int}. ("assert"{ldist{append{'l; 'fr}}} => "assert"{ldist{append{lrem{'k; 'l}; 'fr}}}) }

(* part 124a: the store case's live list lrem{k; dl} @ [k] is dl permuted, when k is in dl: same members, still distinct. *)
interactive lrem_snoc_mem :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- lmem{'j; append{append{lrem{'k; 'dl}; 'k :: nil}; 'fr}} = lmem{'j; append{'dl; 'fr}} in bool }

interactive lrem_snoc_dist :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- "assert"{ldist{append{'dl; 'fr}}} } -->
   sequent { <H> >- "assert"{ldist{append{append{lrem{'k; 'dl}; 'k :: nil}; 'fr}}} }

(* part 124b: store's stepped body (letret_c_body's recipe with lfiltn2 -> lrem{k; dl}): storeR at the store's counter R moves
   the body from the placeholder a_cvar R to the region capv k it stored through, with k moved to the end of the live list. *)
interactive store_body 'R 'k :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- bdepth{'b} = 1 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- "assert"{wfs2{2; 'b}} } -->
   sequent { <H> >- tc2r{btrue; 'R +@ 1; append{lrem{'k; 'dl}; 'R :: nil}; subst{'b; a_cvar{'R}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all j: int. ("assert"{lmem{'j; 'dl}} => 'j < 'R) } -->
   sequent { <H> >- all j: int. ("assert"{occ2{'j; 'b}} => 'j < 'R) } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- all n2: int. ('R <= 'n2 => tc2r{btrue; 'n2; append{lrem{'k; 'dl}; 'k :: nil}; subst{'b; capv{'k}}} = inl{'T} in BTerm{0} + unit) }

(* part 124c: what a successful store did to the store: it names the region it was given, and keeps the region table (so the
   live set and rend are unchanged). *)
interactive st_store_facts 'p 'i 'v :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'r in int * Store } -->
   sequent { <H> >- st_store{'p; 'i; 'v; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- fst{'r} = 'p in int & (all k: int. liveb{snd{'r}; 'k} = liveb{'s; 'k} in bool) & rend{st_r{snd{'r}}} = rend{st_r{'s}} in int }

(* part 124d: THE store CASE of preservation. The capability's value is the region its name names (argev_hd, argl_hd_capcan,
   capcan_named), so the store writes through kc; kc moves to the end of the live list (lrem_snoc_mem / lrem_snoc_dist) and the
   body is typed under capv kc (store_body); the region table, so the live set and rend, are unchanged (st_store_facts). *)
interactive pres2_store 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{store_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{store_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{store_op; nil} :: 'al :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{store_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* part 125a: the unit value's facts (tc2r_vbool's recipe), and valok at ty_unit (valok_vbool's). *)
interactive tc2r_aunit :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- tc2r{bfalse; 'n; 'dl; a_unit} = inl{ty_unit} in BTerm{0} + unit }

interactive wfs2_aunit :
   sequent { <H> >- "assert"{wfs2{0; a_unit}} }

interactive litfix_aunit :
   sequent { <H> >- litfix{lambda{z. 'z}; a_unit} = btrue in bool }

interactive occ2_aunit :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- occ2{'k; a_unit} = bfalse in bool }

interactive valok_aunit :
   sequent { <H> >- valok{a_unit; ty_unit} }

interactive capcan_aunit :
   sequent { <H> >- "assert"{capcan{a_unit}} }

(* part 125b: free's facts: rend does not grow when a region is deleted; a successful free deletes exactly the region p from
   the live set; the live list after a free is lrem{k; dl} (k not in the frame). *)
interactive rend_ldel_le :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- all l: list{int * int}. rend{'l} >= rend{ldel{'l; 'p}} }

interactive st_free_facts 'p :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'r in int * Store } -->
   sequent { <H> >- st_free{'p; 's} = inl{'r} in (int * Store) + unit } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- (all k: int. liveb{snd{'r}; 'k} = band{bnot{beq_int{'p; 'k}}; liveb{'s; 'k}} in bool) & rend{st_r{'s}} >= rend{st_r{snd{'r}}} }

interactive lrem_app_mem :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- lmem{'k; 'fr} = bfalse in bool } -->
   sequent { <H> >- lmem{'j; append{lrem{'k; 'dl}; 'fr}} = band{bnot{beq_int{'k; 'j}}; lmem{'j; append{'dl; 'fr}}} in bool }

(* free's stepped body: valR at the next counter (a_tvar ty_unit becomes the unit value), at every counter from there up. *)
interactive free_body 'R :
   [wf] sequent { <H> >- 'R in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- nlt{ty_unit} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'b} = btrue in bool } -->
   sequent { <H> >- all j: int. ("assert"{occ2{'j; 'b}} => 'j < 'R +@ 1) } -->
   sequent { <H> >- all j: int. ("assert"{lmem{'j; 'dl}} => 'j < 'R +@ 1) } -->
   sequent { <H> >- tc2r{btrue; 'R +@ 1; 'dl; subst{'b; a_tvar{ty_unit}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all n2: int. ('R +@ 1 <= 'n2 => tc2r{btrue; 'n2; 'dl; subst{'b; a_unit}} = inl{'T} in BTerm{0} + unit) }

(* part 125c: THE free CASE of preservation. kc leaves the live list (dl2 = lrem{kc; dl}) and the region table; rend may
   shrink, so shift0 brings the body down to the new store's end. *)
interactive pres2_free 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{free_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{free_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{free_op; nil} :: 'al :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{free_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* part 126a: a numeral names nothing, so it is canonical (isCanN_vencn_c's induction at capcan); then venc's sign split. *)
interactive capcan_vencn :
   sequent { <H> >- all n: nat. "assert"{capcan{vencn{'n}}} }

interactive capcan_venc :
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- "assert"{capcan{venc{'i}}} }

(* part 126b: the alloc and load cases with the capcan conjunct (pres2_alloc / pres2_load's witness; the stepped term is subst{b; capv R} or subst{b; venc x}, canonical by capcan_subst) *)
interactive pres2_alloc_c 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{alloc_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* the load case with the capcan conjunct *)
interactive pres2_load_c 'ty 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{load_op; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* part 127: THE effect CASE of preservation, by the operator: effop is inr off the four effect operators, so a step names one of
   alloc / load / store / free, and that case's lemma applies (same_op_sq rewrites the operator). *)
interactive pres2_eff 'ty 'o 'al 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{eff_op; 'ty :: mk_term{'o; nil} :: 'al :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* O95 Y5 step 8 (part 128): LET CONGRUENCE. A step of let(ty, e1, b) whose bound kid is no ret steps e1 under the same
   store and keeps the let around the result (l2step's let case, its non-ret arm). *)
interactive step_letc_inv 'ty 'o 'st1 :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- mk_term{'o; 'st1} in BTerm{0} } -->
   sequent { <H> >- is_same_op{'o; ret_op} = bfalse in bool } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: mk_term{'o; 'st1} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- exst c2: BTerm{0} * Store. (l2step{(mk_term{'o; 'st1}, 's)} = inl{'c2} in (BTerm{0} * Store) + unit &
      'c1 = (mk_term{let_op; 'ty :: fst{'c2} :: 'b :: nil}, snd{'c2}) in BTerm{0} * Store) }

(* The stepped let keeps its type and body: litfix, wfs2 and capcan of let(ty, e2, b) follow from the old let's and e2's. *)
interactive let_swap_lit 'e1 :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'e2} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{let_op; 'ty :: 'e2 :: 'b :: nil}} = btrue in bool }

interactive let_swap_wfs 'e1 :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{wfs2{2; 'e2}} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_term{let_op; 'ty :: 'e2 :: 'b :: nil}}} }

interactive let_swap_capcan 'e1 :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{capcan{'e2}} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: 'e2 :: 'b :: nil}}} }

(* The let typing inverted at any bound kid (tc2r_letret_inv at e1). *)
interactive tc2r_let_inv :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- exst t1: BTerm{0}. (tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1} = inl{'t1} in BTerm{0} + unit &
      ty_eq2{'t1; 'ty} = btrue in bool &
      ((ty_eq2{'t1; ty_cap} = btrue in bool &
          tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit) or
       (ty_eq2{'t1; ty_cap} = bfalse in bool &
          tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} = inl{'T} in BTerm{0} + unit))) }

(* O95 Y5 step 8 (part 129): THE LINEAR HALF of tc2r_names. On an expression typing every name of the live list occurs
   in the term, or is not below the counter (the let body's placeholder n). namP's token skeleton over usC, the open
   term carrying litfix (so a binder instance's names are the open kid's, occ2_snoc_lf_aux). *)
define unfold_usC : usC{'m; 'n; 'dl; 'e} <-->
   (all T: BTerm{0}. (tc2r{'m; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit => "assert"{'m} =>
      all k: int. ("assert"{lmem{'k; 'dl}} => ("assert"{occ2{'k; 'e}} or 'n <= 'k))))

define unfold_usP : usP{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. (length{'tau} = bdepth{'t} in int => tokN{'tau} => "assert"{litfix{lambda{z. 'z}; 't}} =>
      all m: bool. ("assert"{wfs2{ifthenelse{'m; 2; 0}; 't}} =>
         all n: int. all dl: list{int}. usC{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}}))

interactive usC_wf {| intro [] |} :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- usC{'m; 'n; 'dl; 'e} Type }

interactive usC_tok :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- all y: BTerm{0} + (int + int). ("assert"{decide{'y; ty. nlt{'ty}; r. btrue}} => usC{bfalse; 'n; 'dl; tok2{'y}}) }

interactive usP_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- usP{var{'l; 'r}} }

(* A member makes a list non-empty. *)
interactive lmem_lenpos_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'k; 'l}} => 1 <= length{'l}) }

interactive lmem_one_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{band{beq_int{length{'l}; 1}; beq_int{hd{'l}; 'j}}} => "assert"{lmem{'k; 'l}} => 'k = 'j in int) }

(* usC's ret case: a cap ret's one live name is the name its atom reads; a non-cap ret has no live name. *)
interactive us_ret_case 'a 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{cn2{'a};
      j. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'j}}; inl{ty_cap}; inr{it}};
      x. ifthenelse{beq_int{length{'dl}; 0}; tc2r{bfalse; 'n; nil; 'a}; inr{it}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- "assert"{occ2{'k; 'a}} or 'n <= 'k }

(* usC's if case: the then branch is typed with the whole live list. *)
interactive us_if_case 'a 'e1 'e2 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{tc2r{bfalse; 'n; nil; 'a}; tb. decide{tc2r{btrue; 'n; 'dl; 'e1}; t1. decide{tc2r{btrue; 'n; 'dl; 'e2}; t2.
      ifthenelse{band{ty_eq2{'tb; ty_bool}; ty_eq2{'t1; 't2}}; inl{'t1}; inr{it}};
      x. inr{it}}; x. inr{it}}; x. inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- usC{btrue; 'n; 'dl; 'e1} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- ("assert"{occ2{'k; 'a}} or ("assert"{occ2{'k; 'e1}} or "assert"{occ2{'k; 'e2}})) or 'n <= 'k }

(* O95 Y5 step 8 (part 130): the linear half's let and app cases. A live name the bound kid does not hold is passed to the
   body (lfiltn2). *)
interactive lmem_nocc_lfiltn2_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all dl: list{int}. ("assert"{lmem{'k; 'dl}} => "assert"{bnot{occ2{'k; 'e}}} => "assert"{lmem{'k; lfiltn2{'e; 'dl}}}) }

interactive us_let_case 'ty 'e1 'b 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{'ty}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- decide{tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1}; t1.
      ifthenelse{ty_eq2{'t1; 'ty};
         ifthenelse{ty_eq2{'t1; ty_cap};
            tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}};
            tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}}};
         inr{it}}; x. inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- usC{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- usC{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- ("assert"{occ2{'k; 'e1}} or ("assert"{occ2{'k; subst{'b; a_cvar{'n}}}} or "assert"{occ2{'k; subst{'b; a_tvar{'ty}}}})) or 'n <= 'k }

(* app types its atoms at an empty live list: no live name to account for. *)
interactive us_app_case 'a1 'a2 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{beq_int{length{'dl}; 0};
         decide{tc2r{bfalse; 'n; nil; 'a1}; tfun. decide{tc2r{bfalse; 'n; nil; 'a2}; targ.
            tc_arrow2{'tfun; 'targ}; x. inr{it}}; x. inr{it}}; inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- ("assert"{occ2{'k; 'a1}} or "assert"{occ2{'k; 'a2}}) or 'n <= 'k }

(* O95 Y5 step 8 (part 131): a one-element argument list's head is a closed term. *)
interactive hd0_wf_aux :
   sequent { <H> >- all xs: list{BTerm{0}}. (1 <= length{'xs} => hd{'xs} in BTerm{0}) }

(* O95 Y5 step 8 (part 131): the linear half's effect cases. The capability's name is read by the first argument; every
   other live name is handed to the body. *)
interactive us_alloc_case 'ty 'xs 'b 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_cap}};
      decide{tc2r{bfalse; 'n; nil; hd{'xs}}; targ0. ifthenelse{ty_eq2{'targ0; ty_int};
         tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}}; inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- usC{btrue; 'n +@ 1; append{'dl; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- "assert"{occ2{'k; subst{'b; a_cvar{'n}}}} or 'n <= 'k }

interactive us_load_case 'ty 'xs 'b 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{ty_int}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 2}; ty_eq2{'ty; ty_int}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. ifthenelse{ty_eq2{'tidx; ty_int};
            tc2r{btrue; 'n +@ 1; 'dl; subst{'b; a_tvar{ty_int}}}; inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- usC{btrue; 'n +@ 1; 'dl; subst{'b; a_tvar{ty_int}}} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- "assert"{occ2{'k; subst{'b; a_tvar{ty_int}}}} or 'n <= 'k }

interactive us_store_case 'ty 'xs 'b 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_cvar{'n}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 3}; ty_eq2{'ty; ty_cap}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         decide{tc2r{bfalse; 'n; nil; hd{tl{'xs}}}; tidx. decide{tc2r{bfalse; 'n; nil; hd{tl{tl{'xs}}}}; tval.
            ifthenelse{band{ty_eq2{'tidx; ty_int}; ty_eq2{'tval; ty_int}};
               tc2r{btrue; 'n +@ 1; append{lrem{'j; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}}; inr{it}};
            x. inr{it}}; x. inr{it}};
         inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all j: int. usC{btrue; 'n +@ 1; append{lrem{'j; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- ("assert"{occ2{'k; hd{'xs}}} or "assert"{occ2{'k; subst{'b; a_cvar{'n}}}}) or 'n <= 'k }

interactive us_free_case 'ty 'xs 'b 'T 'dl :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   [wf] sequent { <H> >- subst{'b; a_tvar{ty_unit}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ifthenelse{band{beq_int{length{'xs}; 1}; ty_eq2{'ty; ty_unit}};
      decide{cn2{hd{'xs}}; j. ifthenelse{lmem{'j; 'dl};
         tc2r{btrue; 'n +@ 1; lrem{'j; 'dl}; subst{'b; a_tvar{ty_unit}}}; inr{it}}; x. inr{it}};
      inr{it}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- all j: int. usC{btrue; 'n +@ 1; lrem{'j; 'dl}; subst{'b; a_tvar{ty_unit}}} } -->
   sequent { <H> >- "assert"{lmem{'k; 'dl}} } -->
   sequent { <H> >- ("assert"{occ2{'k; hd{'xs}}} or "assert"{occ2{'k; subst{'b; a_tvar{ty_unit}}}}) or 'n <= 'k }

(* O95 Y5 step 8 (part 132): the dispatcher's tools. An occurrence in any kid is an occurrence in the node's kid
   disjunction (occ2_l1..l4 the other way, at any length); the IH at a kid instance (namP_inst0/1 with litfix). *)
interactive occ2_nth_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. all j: nat. ('j < length{'st} => "assert"{occ2{'k; nth{'st; 'j}}} =>
      "assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}}) }

interactive usP_inst0 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- usP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} in int } -->
   sequent { <H> >- tokN{'tau} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'c}} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'c}} } -->
   sequent { <H> >- usC{'m; 'n; 'dl; substl{'c; map{y. tok2{'y}; 'tau}}} }

interactive usP_inst1 :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- usP{'c} } -->
   sequent { <H> >- bdepth{'c} = length{'tau} +@ 1 in int } -->
   sequent { <H> >- tokN{'tau} } -->
   sequent { <H> >- "assert"{decide{'y; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'c}} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'c}} } -->
   sequent { <H> >- usC{'m; 'n; 'dl; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

(* A name the token does not hold occurs in a binder instance only if it occurs in the open kid (occ2_snoc_lf_aux at id). *)
interactive occ2_inst_rev 'y :
   [wf] sequent { <H> >- 'c in BTerm } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- (length{'tau} +@ 1) <= bdepth{'c} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'c}} } -->
   sequent { <H> >- occ2{'k; tok2{'y}} = bfalse in bool } -->
   sequent { <H> >- "assert"{occ2{'k; subst{substl{'c; map{y. tok2{'y}; 'tau}}; tok2{'y}}}} } -->
   sequent { <H> >- "assert"{occ2{'k; substl{'c; map{y. tok2{'y}; 'tau}}}} }

(* An occurrence in the head argument is an occurrence in the argument list node (one unfolding of argl). *)
interactive occ2_argl_hd 'xs :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   sequent { <H> >- Virl2_typing!argl{'A} = inl{'xs} in list{BTerm} + unit } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- "assert"{occ2{'k; hd{'xs}}} } -->
   sequent { <H> >- "assert"{occ2{'k; 'A}} }

interactive usP_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. usP{'c}} } -->
   sequent { <H> >- usP{mk_bterm{'d; 'op; 'st}} }

(* O95 Y5 step 8 (part 134): the linear half, closed. usP holds of every bterm (bterm induction: usP_var, usP_mk), so on a
   grammatical closed term with literal names fixed, every live name of an expression typing occurs in it or is not below the counter. *)
interactive usP_tait :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- usP{'t} }

interactive tc2r_uses :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{ifthenelse{'m; 2; 0}; 'e}} } -->
   sequent { <H> >- "assert"{litfix{lambda{z. 'z}; 'e}} } -->
   sequent { <H> >- usC{'m; 'n; 'dl; 'e} }

(* O95 Y5 step 8 (part 135): the let congruence's list facts. Filtering distributes over append; a list whose every name occurs
   in e is kept whole by lfilt2 and dropped by lfiltn2, and one with no name occurring the other way round. *)
interactive lfilt2_app_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'b in list{int} } -->
   sequent { <H> >- all a: list{int}. lfilt2{'e; append{'a; 'b}} = append{lfilt2{'e; 'a}; lfilt2{'e; 'b}} in list{int} }

interactive lfiltn2_app_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'b in list{int} } -->
   sequent { <H> >- all a: list{int}. lfiltn2{'e; append{'a; 'b}} = append{lfiltn2{'e; 'a}; lfiltn2{'e; 'b}} in list{int} }

interactive lfilt2_all_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. ((all k: int. ("assert"{lmem{'k; 'l}} => "assert"{occ2{'k; 'e}})) => lfilt2{'e; 'l} = 'l in list{int}) }

interactive lfiltn2_all_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. ((all k: int. ("assert"{lmem{'k; 'l}} => "assert"{occ2{'k; 'e}})) => lfiltn2{'e; 'l} = nil in list{int}) }

interactive lfilt2_none_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. ((all k: int. ("assert"{lmem{'k; 'l}} => "assert"{bnot{occ2{'k; 'e}}})) => lfilt2{'e; 'l} = nil in list{int}) }

interactive lfiltn2_none_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. ((all k: int. ("assert"{lmem{'k; 'l}} => "assert"{bnot{occ2{'k; 'e}}})) => lfiltn2{'e; 'l} = 'l in list{int}) }

(* part 136: tc2r_let_inv's converse, one lemma per arm: a let is typed at dl when its bound kid is typed at lfilt2{e1; dl} and
   its body at the arm's list (the let congruence rebuilds the stepped let's typing by these). *)
interactive tc2r_let_intro_c 't1 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1} = inl{'t1} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'t1; 'ty} = btrue in bool } -->
   sequent { <H> >- ty_eq2{'t1; ty_cap} = btrue in bool } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} = inl{'T} in BTerm{0} + unit }

interactive tc2r_let_intro_n 't1 :
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; lfilt2{'e1; 'dl}; 'e1} = inl{'t1} in BTerm{0} + unit } -->
   sequent { <H> >- ty_eq2{'t1; 'ty} = btrue in bool } -->
   sequent { <H> >- ty_eq2{'t1; ty_cap} = bfalse in bool } -->
   sequent { <H> >- tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} = inl{'T} in BTerm{0} + unit } -->
   sequent { <H> >- tc2r{btrue; 'n; 'dl; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} = inl{'T} in BTerm{0} + unit }

(* part 136: the lfilt2-first permutations of lperm_mem_aux and lperm_dist_aux (the stepped let's live list puts the kid's
   names first). *)
interactive lmem_swap_aux :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'a in list{int} } -->
   [wf] sequent { <H> >- 'b in list{int} } -->
   sequent { <H> >- lmem{'x; append{'a; 'b}} = lmem{'x; append{'b; 'a}} in bool }

interactive ldist_swap_aux :
   [wf] sequent { <H> >- 'b in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- all a: list{int}. ldist{append{append{'a; 'b}; 'fr}} = ldist{append{append{'b; 'a}; 'fr}} in bool }

interactive lperm_mem2_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- all l: list{int}. lmem{'x; append{lfilt2{'e; 'l}; lfiltn2{'e; 'l}}} = lmem{'x; 'l} in bool }

interactive lperm_dist2_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- all l: list{int}. all fr: list{int}. ldist{append{append{lfilt2{'e; 'l}; lfiltn2{'e; 'l}}; 'fr}} = ldist{append{'l; 'fr}} in bool }

(* O95 Y5 step 8 (part 137): a let's facts at its kids, for a general bound kid e1 (letret_kids' forms without e_ret). *)
interactive let_kids_lit 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- litfix{lambda{z. 'z}; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}} = btrue in bool } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'e1} = btrue in bool & litfix{lambda{z. 'z}; 'b} = btrue in bool }

interactive let_kids_wfs :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{is_tyterm2{'ty}} & "assert"{wfs2{2; 'e1}} & "assert"{wfs2{2; 'b}} }

interactive let_kids_capcan 'ty :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} } -->
   sequent { <H> >- "assert"{capcan{'e1}} & "assert"{capcan{'b}} }

(* O95 Y5 step 8 (part 138): under the invariant every name of the term is in its live list (tc2r_names at a counter above the
   name, which inv2f types at), and every name of the live list or the frame is below the store's end (live_rend). These are
   shift0's premises at N = rend. *)
interactive inv2f_names 'T :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- inv2f{'e; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- (all k: int. ("assert"{occ2{'k; 'e}} => "assert"{lmem{'k; 'dl}})) &
      (all k: int. ("assert"{lmem{'k; append{'dl; 'fr}}} => 'k < rend{st_r{'s}})) }

(* part 138: shift0 as an equation: a closed literal-fixed term typed at one counter n0 >= N, whose names and live list are below
   N, has the same typing at every counter >= N. And a name of a let's bound kid is a name of the let. *)
interactive tc2r_shiftup 'N 'n0 :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'n0 in int } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- litfix{lambda{z. 'z}; 'e} = btrue in bool } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 'e}} => 'k < 'N) } -->
   sequent { <H> >- all k: int. ("assert"{lmem{'k; 'dl}} => 'k < 'N) } -->
   sequent { <H> >- 'N <= 'n0 } -->
   sequent { <H> >- tc2r{'m; 'n0; 'dl; 'e} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{'m; 'n; 'dl; 'e} = inl{'t} in BTerm{0} + unit) }

interactive occ2_lete1 'ty 'b :
   [wf] sequent { <H> >- 'x in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   sequent { <H> >- "assert"{occ2{'x; 'e1}} } -->
   sequent { <H> >- "assert"{occ2{'x; mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}}} }

(* O95 Y5 step 8 (part 139): the let congruence's KID INVARIANT. Under the let's invariant the bound kid e1 holds the invariant at
   its own list lfilt2{e1; dl} with the frame lfiltn2{e1; dl} @ fr, at ONE type t1 for every counter (tc2r_let_inv per counter,
   moved down to rend by shift0 at N = rend), and the body is typed at every counter above rend in t1's arm. *)
interactive letc_kid 'ty 'e1 'b 'T :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: 'e1 :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: 'e1 :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- exst t1: BTerm{0}. (inv2f{'e1; 's; 't1; lfilt2{'e1; 'dl}; append{lfiltn2{'e1; 'dl}; 'fr}} &
      ty_eq2{'t1; 'ty} = btrue in bool &
      all n: int. (rend{st_r{'s}} <= 'n =>
         ((ty_eq2{'t1; ty_cap} = btrue in bool &
             tc2r{btrue; 'n +@ 1; append{lfiltn2{'e1; 'dl}; 'n :: nil}; subst{'b; a_cvar{'n}}} = inl{'T} in BTerm{0} + unit) or
          (ty_eq2{'t1; ty_cap} = bfalse in bool &
             tc2r{btrue; 'n +@ 1; lfiltn2{'e1; 'dl}; subst{'b; a_tvar{'ty}}} = inl{'T} in BTerm{0} + unit)))) }

(* O95 Y5 step 8 (part 140): the stepped kid's lists. If e holds the invariant at a with frame l @ fr, then every name of a occurs in e
   (tc2r_uses at rend, every name of a being below rend) and no name of l does (inv2f_names: a name of e is in a, and a @ l is
   distinct), so filtering a @ l by e splits it back into a and l. *)
interactive letc_lists 't 's 'fr :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in list{int} } -->
   [wf] sequent { <H> >- 'l in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- inv2f{'e; 's; 't; 'a; append{'l; 'fr}} } -->
   sequent { <H> >- lfilt2{'e; append{'a; 'l}} = 'a in list{int} & lfiltn2{'e; append{'a; 'l}} = 'l in list{int} }

(* part 140: a term typed at every counter from N names only its live list (inv2f_names' first half: tc2r_names at counter k+1 or N). *)
interactive tc2r_names_all 'T 'N :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'N in int } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   sequent { <H> >- "assert"{wfs2{2; 'e}} } -->
   sequent { <H> >- all n: int. ('N <= 'n => tc2r{btrue; 'n; 'dl; 'e} = inl{'T} in BTerm{0} + unit) } -->
   sequent { <H> >- all k: int. ("assert"{occ2{'k; 'e}} => "assert"{lmem{'k; 'dl}}) }

(* O95 Y5 step 8 (part 137): THE LET CONGRUENCE, with the step of the bound kid's invariant as a premise (pres2_aux's IH). The kid
   e1 = mk_term{o; st1} (no ret) steps to e1' under the same store; its live list is dl1 = lfilt2{e1; dl} with frame
   lfiltn2{e1; dl} @ fr, and the new let's list is dl1' @ lfiltn2{e1; dl}. *)
interactive pres2_letc 'ty 'o 'st1 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'st1 in list{BTerm} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- mk_term{'o; 'st1} in BTerm{0} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- is_same_op{'o; ret_op} = bfalse in bool } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: mk_term{'o; 'st1} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: mk_term{'o; 'st1} :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: mk_term{'o; 'st1} :: 'b :: nil}}} } -->
   sequent { <H> >- all T1: BTerm{0}. all dl1: list{int}. all fr1: list{int}. all c2: BTerm{0} * Store.
      (l2step{(mk_term{'o; 'st1}, 's)} = inl{'c2} in (BTerm{0} * Store) + unit =>
       inv2f{mk_term{'o; 'st1}; 's; 'T1; 'dl1; 'fr1} => "assert"{capcan{mk_term{'o; 'st1}}} =>
       exst dl2: list{int}. (inv2f{fst{'c2}; snd{'c2}; 'T1; 'dl2; 'fr1} & "assert"{capcan{fst{'c2}}})) } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: mk_term{'o; 'st1} :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* O95 Y5 step 8 (part 141): capcan of the L1 language. No L1 operator is a name former, so every L1 term (in particular every
   primitive's result, interp_lang) is canonical: the value half of capcan preservation for let-ret and app. *)
interactive sig1_ne_cvar : sequent { <H> >- all_list{sig_ops{sig1}; y. is_same_op{'y; cvar_op} = bfalse in bool} }

interactive capcan_kids_rev :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. "assert"{capcan{'c}}} =>
      "assert"{list_ind{map{x. capcan{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}}) }

interactive capcan_node :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- is_same_op{'op; cvar_op} = bfalse in bool } -->
   sequent { <H> >- is_same_op{'op; capv_op} = bfalse in bool } -->
   sequent { <H> >- all_list{'st; c. "assert"{capcan{'c}}} } -->
   sequent { <H> >- "assert"{capcan{mk_bterm{'d; 'op; 'st}}} }

interactive l1lang_capcan :
   sequent { <H> >- all t: L1Lang{sig1}. "assert"{capcan{'t}} }

(* part 142: a primitive's value is an L1 term (interp_lang under prim_valok's aeval chain), hence canonical; and an atom's
   value is canonical when the atom is (the atom itself, or a primitive's L1 result). *)
interactive prim_lang 'x 'y :
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'y in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- dest_bterm{'x; l1, r1. inr{it}; d1, p, st1. dest_bterm{'y; l2, r2. inr{it}; d2, c1, as1.
      ifthenelse{is_same_op{'c1; cons_op}; decide{aeval{hd{'as1}}; v1. dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
         ifthenelse{is_same_op{'c2; nil_op}; interp{'p; 'v1; 'v1}; ifthenelse{is_same_op{'c2; cons_op};
            decide{aeval{hd{'as2}}; v2. interp{'p; 'v1; 'v2}; x. inr{it}}; inr{it}}}}; x. inr{it}}; inr{it}}}} =
      inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- 'v in L1Lang{sig1} }

interactive aeval2_capcan 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- "assert"{capcan{'a}} } -->
   sequent { <H> >- aeval2{'a} = inl{'v} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{capcan{'v}} }

(* O95 Y5 step 8 (part 143): capcan preservation for if (the step selects a branch, which is a canonical kid). *)
interactive if_kids_capcan 'a :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   sequent { <H> >- "assert"{capcan{e_if{'a; 'e1; 'e2}}} } -->
   sequent { <H> >- "assert"{capcan{'e1}} & "assert"{capcan{'e2}} }

interactive pres2_if_c 'a 'e1 'e2 's 'dl :
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- l2step{(e_if{'a; 'e1; 'e2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{e_if{'a; 'e1; 'e2}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{e_if{'a; 'e1; 'e2}}} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* part 144: the let-ret case WITH capcan (pres2_letret_c's arm as is; the non-cap arm's value is canonical by aeval2_capcan, so
   the stepped body subst{b; v} is by capcan_subst). *)
interactive pres2_letret_cc 'ty 'a 'b 's 'dl :
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'b in BTerm{1} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil}}} } -->
   [wf] sequent { <H> >- mk_term{let_op; 'ty :: e_ret{'a} :: 'b :: nil} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* O95 Y5 step 8 (part 145): capcan preservation for app. An application of canonical values is canonical (app_val substitutes
   the canonical argument, and for fix the canonical closure, into a canonical body: capcan_subst once or twice). *)
interactive app_kids_capcan :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   sequent { <H> >- "assert"{capcan{e_app{'a1; 'a2}}} } -->
   sequent { <H> >- "assert"{capcan{'a1}} & "assert"{capcan{'a2}} }

interactive app_val_capcan 'f 'v :
   [wf] sequent { <H> >- 'f in BTerm{0} } -->
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- "assert"{capcan{'f}} } -->
   sequent { <H> >- "assert"{capcan{'v}} } -->
   sequent { <H> >- app_val{'f; 'v} = inl{'e} in BTerm{0} + unit } -->
   sequent { <H> >- "assert"{capcan{'e}} }

interactive pres2_app_cc 'a1 'a2 's 'dl :
   [wf] sequent { <H> >- 'a1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'a2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(e_app{'a1; 'a2}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{e_app{'a1; 'a2}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{e_app{'a1; 'a2}}} } -->
   [wf] sequent { <H> >- e_app{'a1; 'a2} in BTerm{0} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* O95 Y5 step 8 (part 146): THE BRIDGES pres2_aux needs. sound2_aux's induction meets a node mk_bterm{0; op; st}; the
   preservation cases are stated over the named forms. A list of known length is its own expansion, so a closed node whose
   operator's shape is known IS the named form (adeq's len3_eta / let_eta, ported). *)
interactive p2len0_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 0 in int } -->
   sequent { <H> >- 'l ~ nil }

interactive p2len2_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 2 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; cons{hd{tl{'l}}; nil}} }

interactive p2len3_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 3 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; cons{hd{tl{'l}}; cons{hd{tl{tl{'l}}}; nil}}} }

interactive p2len4_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 4 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; cons{hd{tl{'l}}; cons{hd{tl{tl{'l}}}; cons{hd{tl{tl{tl{'l}}}}; nil}}}} }

interactive p2len1_eta :
   [wf] sequent { <H> >- 'l in list } -->
   sequent { <H> >- length{'l} = 1 in int } -->
   sequent { <H> >- 'l ~ cons{hd{'l}; nil} }

interactive p2ret_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; ret_op; 'st} ~ e_ret{hd{'st}} }

interactive p2app_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; app_op; 'st} ~ e_app{hd{'st}; hd{tl{'st}}} }

interactive p2if_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; if_op; 'st} ~ e_if{hd{'st}; hd{tl{'st}}; hd{tl{tl{'st}}}} }

interactive p2let_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; let_op; 'st} ~ mk_term{let_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: nil} }

interactive p2eff_eta :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- mk_bterm{0; eff_op; 'st} ~ mk_term{eff_op; hd{'st} :: hd{tl{'st}} :: hd{tl{tl{'st}}} :: hd{tl{tl{tl{'st}}}} :: nil} }

(* O95 Y5 step 8 (part 147): an L2 program's effect node names its operator by a childless node (wfs2's eff clause). *)
interactive p2eff_opkid 'st :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- "assert"{wfs2{2; mk_bterm{0; eff_op; 'st}}} } -->
   [main] sequent { <H>; o: Operator; hd{tl{'st}} ~ mk_term{'o; nil} >- 'C } -->
   sequent { <H> >- 'C }

(* The preservation cases at a closed NODE (the form sound2_aux's induction meets), by the bridges onto the named cases. *)
interactive pres2n_if 'st 's 'dl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_bterm{0; if_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_bterm{0; if_op; 'st}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_bterm{0; if_op; 'st}}} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

interactive pres2n_app 'st 's 'dl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_bterm{0; app_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_bterm{0; app_op; 'st}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_bterm{0; app_op; 'st}}} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

interactive pres2n_eff 'st 's 'dl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{eff_op}; 'st} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_bterm{0; eff_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_bterm{0; eff_op; 'st}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_bterm{0; eff_op; 'st}}} } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* the let carries its bound kid's preservation at the same store (pres2_aux's IH). *)
interactive pres2n_let 'st 's 'dl :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'T in BTerm{0} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'fr in list{int} } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- l2step{(mk_bterm{0; let_op; 'st}, 's)} = inl{'c1} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- inv2f{mk_bterm{0; let_op; 'st}; 's; 'T; 'dl; 'fr} } -->
   sequent { <H> >- "assert"{capcan{mk_bterm{0; let_op; 'st}}} } -->
   sequent { <H> >- all T1: BTerm{0}. all dl1: list{int}. all fr1: list{int}. all c2: BTerm{0} * Store.
      (l2step{(hd{tl{'st}}, 's)} = inl{'c2} in (BTerm{0} * Store) + unit =>
       inv2f{hd{tl{'st}}; 's; 'T1; 'dl1; 'fr1} => "assert"{capcan{hd{tl{'st}}}} =>
       exst dl2: list{int}. (inv2f{fst{'c2}; snd{'c2}; 'T1; 'dl2; 'fr1} & "assert"{capcan{fst{'c2}}})) } -->
   sequent { <H> >- exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}) }

(* PRESERVATION (Y5 step 8): one step of a closed, typed, canonical L2 program under an ok store keeps the invariant at the
   same type and frame, for some new live list, and keeps the program canonical. By induction on the term: only let recurses,
   into its bound term (sound2_aux's skeleton). *)
interactive pres2_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- bdepth{'t} = 0 in nat => all s: Store. (store_ok{'s} => all T: BTerm{0}. all dl: list{int}. all fr: list{int}.
      all c1: BTerm{0} * Store. (l2step{('t, 's)} = inl{'c1} in (BTerm{0} * Store) + unit => inv2f{'t; 's; 'T; 'dl; 'fr} =>
      "assert"{capcan{'t}} => exst dl2: list{int}. (inv2f{fst{'c1}; snd{'c1}; 'T; 'dl2; 'fr} & "assert"{capcan{fst{'c1}}}))) }
