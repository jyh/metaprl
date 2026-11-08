(*
 * O95 VIR L2, the MetaPRL arm: sem (Y5) part 4, LOCAL UNCOUNTED DRAFT.  The runtime checker tc2r is
 * equivariant under an injective renaming of capability names that shifts the name counter: the
 * renaming lemma alloc (a_cvar{n} -> capv{p}) and store (n -> k) instantiate.  Names are read by tc2r
 * only through integer equality (beq_int, lmem, lrem, occ2), so the list facts below are the core.
 *)
extends Virl2_sems

open Basic_tactics

(* No literal type token occurs in t (true of every L2Run term: tvar_op is not in l2run_ops). *)
define unfold_ntv : ntv{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{is_same_op{'op; tvar_op}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive ntv_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ntv{'t} in bool }

interactive ntv_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- ntv{'t} in bool }

(* Integer equality is preserved by a renaming injective on the pair. *)
interactive beq_ren :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- 'rho 'a = 'rho 'b in int => 'a = 'b in int } -->
   sequent { <H> >- beq_int{'rho 'a; 'rho 'b} ~ beq_int{'a; 'b} }

(* One step of the name-list readers. *)
interactive_rw lmem_cons : lmem{'k; 'h :: 't} <--> bor{beq_int{'h; 'k}; lmem{'k; 't}}
interactive_rw lrem_cons : lrem{'k; 'h :: 't} <--> ifthenelse{beq_int{'h; 'k}; lrem{'k; 't}; 'h :: lrem{'k; 't}}

(* Membership and removal commute with a renaming injective on the list and the name. *)
interactive lmem_ren_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) =>
      lmem{'rho 'k; map{x. 'rho 'x; 'dl}} = lmem{'k; 'dl} in bool) }

interactive lmem_ren :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int)) } -->
   sequent { <H> >- lmem{'rho 'k; map{x. 'rho 'x; 'dl}} ~ lmem{'k; 'dl} }

interactive lrem_ren_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) =>
      lrem{'rho 'k; map{x. 'rho 'x; 'dl}} = map{x. 'rho 'x; lrem{'k; 'dl}} in list{int}) }

interactive lrem_ren :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int)) } -->
   sequent { <H> >- lrem{'rho 'k; map{x. 'rho 'x; 'dl}} ~ map{x. 'rho 'x; lrem{'k; 'dl}} }

(* No literal capability name or type token in t: names and type tokens enter only through the instance's tokens. *)
define unfold_nlt : nlt{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. btrue; d, op, st.
      ifthenelse{bor{is_same_op{'op; tvar_op}; bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}}}; bfalse;
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}}}}} 't

interactive nlt_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nlt{'t} in bool }

interactive nlt_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- nlt{'t} in bool }

(* A token's name (either kind) and its type, and a renaming of an optional name. *)
define unfold_nmo : nmo{'y} <--> decide{'y; ty. inr{it}; r. decide{'r; k. inl{'k}; p. inl{'p}}}
define unfold_tyo : tyo{'y} <--> decide{'y; ty. inl{'ty}; r. inr{it}}
define unfold_omap : omap{'rho; 'o} <--> decide{'o; k. inl{'rho 'k}; u. inr{it}}

interactive nmo_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- nmo{'y} in int + unit }

interactive tyo_wf {| intro [] |} :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tyo{'y} in BTerm{0} + unit }

interactive omap_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'o in int + unit } -->
   sequent { <H> >- omap{'rho; 'o} in int + unit }

(* The renaming on tokens: a type token is unchanged and name-free; a name token goes to a name token (either kind) named rho k. *)
define unfold_tokR : tokR{'rho; 'y; 'z} <-->
   ((tyo{'z} = tyo{'y} in BTerm{0} + unit) & ((nmo{'z} = omap{'rho; nmo{'y}} in int + unit) &
      "assert"{decide{'y; ty. nlt{'ty}; r. btrue}}))

define unfold_rtokR : rtokR{'rho; 'tau; 'tau2} <-->
   (length{'tau2} = length{'tau} in int & all i: nat. ('i < length{'tau} => tokR{'rho; nth{'tau; 'i}; nth{'tau2; 'i}}))

interactive tokR_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'z in BTerm{0} + (int + int) } -->
   sequent { <H> >- tokR{'rho; 'y; 'z} Type }

interactive rtokR_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} Type }

(* Weakening a term's depth by m binders (bind_subst_nth_prefix_wf2 at prefix 0). *)
interactive bindn_wf :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'c in BTerm } -->
   sequent { <H> >- bind{'m; 'c} in BTerm{bdepth{'c} +@ 'm} }

(* The name readers ignore outer binders added by bind (a token reached under binders is bind{m; token}). *)
interactive vdec_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{bind{'m; 't}} = vdec{'t} in int }

interactive vdec_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- vdec{bind{'m; 't}} ~ vdec{'t} }

interactive is_num_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_num{bind{'m; 't}} = is_num{'t} in bool }

interactive is_num_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_num{bind{'m; 't}} ~ is_num{'t} }

(* occ2's two list reads under bind: the name branch pointwise, the recursive branch from the kids' instances. *)
interactive lind_name_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all l: list{BTerm}.
      list_ind{map{y. bind{'m; 'y}; 'l}; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'k}; bfalse}} =
      list_ind{'l; bfalse; h, tl, r. ifthenelse{is_num{'h}; beq_int{vdec{'h}; 'k}; bfalse}} in bool }

interactive occ2_map_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. occ2{'k; bind{'m; 'c}} = occ2{'k; 'c} in bool} =>
      map{y. occ2{'k; bind{'m; 'y}}; 'st} = map{x. occ2{'k; 'x}; 'st} in list{bool}) }

interactive occ2_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ2{'k; bind{'m; 't}} = occ2{'k; 't} in bool }

interactive occ2_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- occ2{'k; bind{'m; 't}} ~ occ2{'k; 't} }

(* occR, part 1: a term with no literal name or type token has no name occurrence at all. *)
interactive nlt_occ2_laux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. ("assert"{nlt{'c}} => occ2{'k; 'c} = bfalse in bool)} =>
      ("assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
         list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}} = bfalse in bool)) }

interactive nlt_occ2_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nlt{'t}} => occ2{'k; 't} = bfalse in bool }

interactive nlt_occ2 :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- "assert"{nlt{'t}} } -->
   sequent { <H> >- occ2{'k; 't} ~ bfalse }

(* occR, part 2: occ2 on one token reads only its name (a type token is name-free by its nlt). *)
interactive occ_tok :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- "assert"{decide{'y; ty. nlt{'ty}; r. btrue}} } -->
   sequent { <H> >- occ2{'a; tok2{'y}} ~ decide{nmo{'y}; b. beq_int{'b; 'a}; u. bfalse} }

(* occR, part 3: one token pair related by tokR, read at a name injective against the token's name. *)
interactive occ_tokR :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'z in BTerm{0} + (int + int) } -->
   sequent { <H> >- tokR{'rho; 'y; 'z} } -->
   sequent { <H> >- all b: int. (nmo{'y} = inl{'b} in int + unit => ('rho 'b = 'rho 'a in int => 'b = 'a in int)) } -->
   sequent { <H> >- occ2{'rho 'a; tok2{'z}} = occ2{'a; tok2{'y}} in bool }

(* occR, part 4: an nlt node's children are nlt (cvf_kids' copy). *)
interactive nlt_kids_aux :
   sequent { <H> >- all st: list{BTerm}. ("assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      all_list{'st; c. "assert"{nlt{'c}}}) }

interactive nlt_kids :
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- "assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} } -->
   sequent { <H> >- all_list{'st; c. "assert"{nlt{'c}}} }

(* An instance by fewer tokens than binders is a BTerm. *)
interactive substl_tok2_wf :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- substl{'x; map{y. tok2{'y}; 'tau}} in BTerm }

(* occR, part 5: occ2 is equivariant on R-related instances of an nlt term, at a name injective against the
   instance's token names (cvf_substl_aux's shape: the tokens fixed, induction on the term). *)
interactive occR_kids :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'tau} <= bdepth{'c} => ("assert"{nlt{'c}} =>
         occ2{'rho 'a; substl{'c; map{y. tok2{'y}; 'tau2}}} = occ2{'a; substl{'c; map{y. tok2{'y}; 'tau}}} in bool))} =>
      (all_list{'st; c. "assert"{nlt{'c}}} =>
      map{x. occ2{'rho 'a; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau2}}; 'st}} =
         map{x. occ2{'a; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool})))) }

interactive occR_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- all i: nat. all b: int. ('i < length{'tau} => (nmo{nth{'tau; 'i}} = inl{'b} in int + unit =>
      ('rho 'b = 'rho 'a in int => 'b = 'a in int))) } -->
   sequent { <H> >- all x: BTerm. (length{'tau} <= bdepth{'x} => ("assert"{nlt{'x}} =>
      occ2{'rho 'a; substl{'x; map{y. tok2{'y}; 'tau2}}} = occ2{'a; substl{'x; map{y. tok2{'y}; 'tau}}} in bool)) }

(* The kids' instances of a node by tok2 tokens are BTerms (the list half of substl_tok2_wf). *)
interactive substl_map_tok2_wf :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} => map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st} in list{BTerm})) }

interactive occ2_map_tok2_wf 'sh 'd :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'sh in list{nat} } -->
   [wf] sequent { <H> >- 'd in nat } -->
   sequent { <H> >- length{'tau} <= 'd } -->
   sequent { <H> >- all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} } -->
   sequent { <H> >- map{x. occ2{'b; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool} }

(* occS: occR with the injectivity restricted to the names that OCCUR in the instance (the renP motive's S:
   at store an unused token may carry the swapped name, so injectivity against every token name is too strong). *)
interactive occS_kids :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'tau} <= bdepth{'c} => ("assert"{nlt{'c}} =>
         ((all b: int. ("assert"{occ2{'b; substl{'c; map{y. tok2{'y}; 'tau}}}} => ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
         occ2{'rho 'a; substl{'c; map{y. tok2{'y}; 'tau2}}} = occ2{'a; substl{'c; map{y. tok2{'y}; 'tau}}} in bool)))} =>
      (all_list{'st; c. "assert"{nlt{'c}}} =>
      ((all b: int. ("assert"{list_ind{map{x. occ2{'b; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}}; bfalse; h, tl, r. bor{'h; 'r}}} =>
         ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
      map{x. occ2{'rho 'a; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau2}}; 'st}} =
         map{x. occ2{'a; 'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool}))))) }

interactive occS_aux :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- all x: BTerm. (length{'tau} <= bdepth{'x} => ("assert"{nlt{'x}} =>
      ((all b: int. ("assert"{occ2{'b; substl{'x; map{y. tok2{'y}; 'tau}}}} => ('rho 'b = 'rho 'a in int => 'b = 'a in int))) =>
      occ2{'rho 'a; substl{'x; map{y. tok2{'y}; 'tau2}}} = occ2{'a; substl{'x; map{y. tok2{'y}; 'tau}}} in bool))) }

(* tyE: a type position read as a type (ty_eq2 or no_cap true) holds only type operators, so two token instances of it agree. *)
define unfold_tyop : tyop{'t} <-->
   fix{f. lambda{t. dest_bterm{'t; l, r. bfalse; d, op, st.
      ifthenelse{bor{is_same_op{'op; int_op}; bor{is_same_op{'op; bool_op}; bor{is_same_op{'op; unit_op};
         bor{is_same_op{'op; cap_op}; is_same_op{'op; arrow_op}}}}};
         list_ind{map{x. 'f 'x; 'st}; btrue; h, tl, r. band{'h; 'r}}; bfalse}}}} 't

interactive tyop_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyop{'t} in bool }

interactive tyop_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyop{'t} in bool }

interactive tyop_map_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. tyop{bind{'m; 'c}} = tyop{'c} in bool} =>
      map{y. tyop{bind{'m; 'y}}; 'st} = map{x. tyop{'x}; 'st} in list{bool}) }

interactive tyop_bind_aux :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyop{bind{'m; 't}} = tyop{'t} in bool }

interactive tyop_bind :
   [wf] sequent { <H> >- 'm in nat } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- tyop{bind{'m; 't}} ~ tyop{'t} }

interactive tyop_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tyop{tok2{'y}} ~ bfalse }

interactive tyop_kids :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. (length{'tau} <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. (length{'tau} <= bdepth{'c} => ("assert"{tyop{substl{'c; map{y. tok2{'y}; 'tau}}}} =>
         substl{'c; map{y. tok2{'y}; 'tau2}} = substl{'c; map{y. tok2{'y}; 'tau}} in BTerm))} =>
      ("assert"{list_ind{map{x. tyop{'x}; map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st}}; btrue; h, tl, r. band{'h; 'r}}} =>
      map{y. substl{'y; map{z. tok2{'z}; 'tau2}}; 'st} = map{y. substl{'y; map{z. tok2{'z}; 'tau}}; 'st} in list{BTerm})))) }

(* tyE: an instance that is all type operators does not read its tokens. *)
interactive tyop_substl_aux :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- all x: BTerm. (length{'tau} <= bdepth{'x} => ("assert"{tyop{substl{'x; map{y. tok2{'y}; 'tau}}}} =>
      substl{'x; map{y. tok2{'y}; 'tau2}} = substl{'x; map{y. tok2{'y}; 'tau}} in BTerm)) }

interactive tyop_substl :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- "assert"{tyop{substl{'x; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- substl{'x; map{y. tok2{'y}; 'tau2}} ~ substl{'x; map{y. tok2{'y}; 'tau}} }

(* tyR glue (L1's ty_eq_tyterm, ported to L2's five type operators): a position read as a type by ty_eq2
   (either side) or no_cap is a type term, and a type term is all type operators. *)
define unfold_is_tyterm2 : is_tyterm2{'t} <-->
   fix{q. lambda{t. dest_bterm{'t; l, r. bfalse; d, o, s.
      ifthenelse{is_same_op{'o; int_op}; btrue;
      ifthenelse{is_same_op{'o; bool_op}; btrue;
      ifthenelse{is_same_op{'o; unit_op}; btrue;
      ifthenelse{is_same_op{'o; cap_op}; btrue;
      ifthenelse{is_same_op{'o; arrow_op}; band{'q hd{'s}; 'q hd{tl{'s}}};
      bfalse}}}}}}}} 't

interactive_rw is_tyterm2_var :
   ('l in nat) --> ('r in nat) -->
   is_tyterm2{var{'l; 'r}} <--> bfalse

interactive_rw is_tyterm2_mk :
   ('d in nat) --> ('op in Operator) --> ('st in list{BTerm}) --> compatible_shapes{'d; shape{'op}; 'st} -->
   is_tyterm2{mk_bterm{'d; 'op; 'st}} <-->
      ifthenelse{is_same_op{'op; int_op}; btrue;
      ifthenelse{is_same_op{'op; bool_op}; btrue;
      ifthenelse{is_same_op{'op; unit_op}; btrue;
      ifthenelse{is_same_op{'op; cap_op}; btrue;
      ifthenelse{is_same_op{'op; arrow_op}; band{is_tyterm2{hd{'st}}; is_tyterm2{hd{tl{'st}}}};
      bfalse}}}}}

interactive is_tyterm2_aux :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm2{'t} in bool }

interactive is_tyterm2_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- is_tyterm2{'t} in bool }

interactive ty_eq2_tyterm2 'b :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- ty_eq2{'a; 'b} = btrue in bool } -->
   sequent { <H> >- is_tyterm2{'a} = btrue in bool }

interactive ty_eq2_tyterm2r 'a :
   [wf] sequent { <H> >- 'a in BTerm } -->
   [wf] sequent { <H> >- 'b in BTerm } -->
   sequent { <H> >- ty_eq2{'a; 'b} = btrue in bool } -->
   sequent { <H> >- is_tyterm2{'b} = btrue in bool }

interactive no_cap_tyterm2 :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- no_cap{'a} = btrue in bool } -->
   sequent { <H> >- is_tyterm2{'a} = btrue in bool }

interactive tyterm2_tyop :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- is_tyterm2{'a} = btrue in bool } -->
   sequent { <H> >- tyop{'a} = btrue in bool }

interactive tyop_nlt_kids :
   sequent { <H> >- all st: list{BTerm}. (all_list{'st; c. (tyop{'c} = btrue in bool => nlt{'c} = btrue in bool)} =>
      ("assert"{list_ind{map{x. tyop{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}} =>
      "assert"{list_ind{map{x. nlt{'x}; 'st}; btrue; h, tl, r. band{'h; 'r}}})) }

interactive tyop_nlt :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- tyop{'a} = btrue in bool } -->
   sequent { <H> >- nlt{'a} = btrue in bool }

(* tyR: ty_eq2 (instance on either side) and no_cap give one answer on two token instances of the same term:
   if either instance is all type operators the two are the same term (tyop_substl, both ways); if neither is,
   both answers are false (a true answer reads a type term, and a type term is all type operators). *)
interactive tyR_r :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- ty_eq2{'T; substl{'x; map{y. tok2{'y}; 'tau2}}} = ty_eq2{'T; substl{'x; map{y. tok2{'y}; 'tau}}} in bool }

interactive tyR_l :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- ty_eq2{substl{'x; map{y. tok2{'y}; 'tau2}}; 'T} = ty_eq2{substl{'x; map{y. tok2{'y}; 'tau}}; 'T} in bool }

interactive tyR_nc :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- no_cap{substl{'x; map{y. tok2{'y}; 'tau2}}} = no_cap{substl{'x; map{y. tok2{'y}; 'tau}}} in bool }

(* renP's token case: the checker reads a token only for its kind and, on a type token, its type. *)
interactive tok_val :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- tc2r{'m; 'n; 'dl; tok2{'y}} ~ ifthenelse{'m; inr{it}; tyo{'y}} }

(* So two tokens related by tokR are checked alike, whatever the counters and name lists. *)
interactive ren_tok 'rho :
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'z in BTerm{0} + (int + int) } -->
   sequent { <H> >- tokR{'rho; 'y; 'z} } -->
   sequent { <H> >- tc2r{'m; 'n2; 'dl2; tok2{'z}} ~ tc2r{'m; 'n; 'dl; tok2{'y}} }

(* renP, the renaming motive (rho is a parameter; tau, tau2, the counters and the name list vary down the recursion).
   injS: rho is injective on the names the instance mentions, the live names, and every name from the counter up. *)
define unfold_inS : inS{'a; 'e; 'dl; 'n} <-->
   ("assert"{bor{occ2{'a; 'e}; lmem{'a; 'dl}}} or 'n <= 'a)

define unfold_injS : injS{'rho; 'e; 'dl; 'n} <-->
   all a: int. all b: int. (inS{'a; 'e; 'dl; 'n} => (inS{'b; 'e; 'dl; 'n} => ('rho 'a = 'rho 'b in int => 'a = 'b in int)))

define unfold_renP : renP{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all tau2: list{BTerm{0} + (int + int)}. all n: int. all n2: int.
   all dl: list{int}. all m: bool. (length{'tau} = bdepth{'t} in int => (rtokR{'rho; 'tau; 'tau2} =>
      (nlt{'t} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; 'dl; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
         tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; substl{'t; map{y. tok2{'y}; 'tau2}}} ~
         tc2r{'m; 'n; 'dl; substl{'t; map{y. tok2{'y}; 'tau}}})))))

interactive inS_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} Type }

interactive injS_wf {| intro [] |} :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- injS{'rho; 'e; 'dl; 'n} Type }

interactive renP_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- renP{'rho; var{'l; 'r}} }

(* renP's companions: the prim branch's two bodies and the eff branch's argument list, read by the runtime checker
   (srcRest / srcArg / srcEffa's tc2r halves, verbatim), compared across the renaming. *)
define unfold_rRest : rRest{'e; 'p; 't1; 'n} <-->
   dest_bterm{'e; l3, r3. inr{it}; d3, c2, as2.
   ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
   ifthenelse{is_same_op{'c2; cons_op};
      decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}}

define unfold_rArg : rArg{'e; 'p; 'n} <-->
   dest_bterm{'e; l2, r2. inr{it}; d2, c1, as1.
   ifthenelse{is_same_op{'c1; cons_op};
      decide{tc2r{bfalse; 'n; nil; hd{'as1}}; t1.
         dest_bterm{hd{tl{'as1}}; l3, r3. inr{it}; d3, c2, as2.
            ifthenelse{is_same_op{'c2; nil_op}; pty1{'p; 't1};
            ifthenelse{is_same_op{'c2; cons_op};
               decide{tc2r{bfalse; 'n; nil; hd{'as2}}; t2. pty{'p; 't1; 't2}; x. inr{it}}; inr{it}}}};
         x. inr{it}};
      inr{it}}}

define unfold_rEffa : rEffa{'e; 'n; 'k} <-->
   decide{Virl2_typing!argl{'e}; xs. ifthenelse{lt_bool{'k; length{'xs}}; tc2r{bfalse; 'n; nil; nth{'xs; 'k}}; inr{it}}; x. inr{it}}

define unfold_renRest : renRest{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all tau2: list{BTerm{0} + (int + int)}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (rtokR{'rho; 'tau; 'tau2} =>
      (nlt{'t} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all p: Operator. all t1: BTerm{0}.
         rRest{substl{'t; map{y. tok2{'y}; 'tau2}}; 'p; 't1; 'n2} ~ rRest{substl{'t; map{y. tok2{'y}; 'tau}}; 'p; 't1; 'n})))))

define unfold_renArg : renArg{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all tau2: list{BTerm{0} + (int + int)}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (rtokR{'rho; 'tau; 'tau2} =>
      (nlt{'t} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all p: Operator.
         rArg{substl{'t; map{y. tok2{'y}; 'tau2}}; 'p; 'n2} ~ rArg{substl{'t; map{y. tok2{'y}; 'tau}}; 'p; 'n})))))

define unfold_renEffa : renEffa{'rho; 't} <-->
   all tau: list{BTerm{0} + (int + int)}. all tau2: list{BTerm{0} + (int + int)}. all n: int. all n2: int.
   (length{'tau} = bdepth{'t} in int => (rtokR{'rho; 'tau; 'tau2} =>
      (nlt{'t} = btrue in bool => (injS{'rho; substl{'t; map{y. tok2{'y}; 'tau}}; nil; 'n} =>
      ((all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int) =>
      all k: nat.
         rEffa{substl{'t; map{y. tok2{'y}; 'tau2}}; 'n2; 'k} ~ rEffa{substl{'t; map{y. tok2{'y}; 'tau}}; 'n; 'k})))))

(* On a token all three read inr. *)
interactive rRest_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- rRest{tok2{'y}; 'p; 't1; 'n} ~ inr{it} }

interactive rArg_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- rArg{tok2{'y}; 'p; 'n} ~ inr{it} }

interactive rEffa_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- rEffa{tok2{'y}; 'n; 'k} ~ inr{it} }

interactive renRest_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- renRest{'rho; var{'l; 'r}} }

interactive renArg_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- renArg{'rho; var{'l; 'r}} }

interactive renEffa_var :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- renEffa{'rho; var{'l; 'r}} }

(* The node cases' kid obligations. A kid's occurrence is an occurrence in the disjunction over the kids. *)
interactive occ2_kid_aux :
   [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- all st: list{BTerm}. all i: nat. ('i < length{'st} => ("assert"{occ2{'k; nth{'st; 'i}}} =>
      "assert"{list_ind{map{x. occ2{'k; 'x}; 'st}; bfalse; h, tl, r. bor{'h; 'r}}})) }

(* occ2 at a node that is not a name: an occurrence in a kid is an occurrence in the node. *)
interactive occ2_mk_kid 'i :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- "assert"{occ2{'k; nth{'st; 'i}}} } -->
   sequent { <H> >- "assert"{occ2{'k; mk_bterm{'d; 'op; 'st}}} }

(* A node with nlt true is not a name. *)
interactive nlt_mk_ncv 'd 'st :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool }

(* injS at a node that is not a name gives injS at each kid. *)
interactive injS_kid 'd 'op :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- injS{'rho; mk_bterm{'d; 'op; 'st}; 'dl; 'n} } -->
   sequent { <H> >- injS{'rho; nth{'st; 'i}; 'dl; 'n} }

(* A kid of a node with nlt true has nlt true. *)
interactive nlt_kid 'd 'op :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- nlt{nth{'st; 'i}} = btrue in bool }

(* The renaming motive at a binder-free kid of a node, from the node's own hypotheses (the shape renP_mk unrolls to). *)
interactive renP_kid0 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}} ~
      tc2r{'m; 'n; 'dl; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} }

(* The node case of the prim branch's tail body, across the renaming. *)
interactive renRest_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- renRest{'rho; mk_bterm{'d; 'op; 'st}} }

(* renRest's motive at a binder-free kid of a node, from the node's own hypotheses (renP_kid0 with dl = nil). *)
interactive renRest_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   [wf] sequent { <H> >- 't1 in BTerm{0} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renRest{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rRest{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; 'p; 't1; 'n2} ~
      rRest{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'p; 't1; 'n} }

(* The node case of the prim branch's argument body, across the renaming. *)
interactive renArg_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renRest{'rho; 'c}} } -->
   sequent { <H> >- renArg{'rho; mk_bterm{'d; 'op; 'st}} }

(* The argument list's length plus one, 0 when the term is not an argument list. argl reads only nil and cons nodes and a token is
   neither, so two token instances of one term agree on it. *)
define unfold_alen : alen{'e} <--> decide{Virl2_typing!argl{'e}; xs. length{'xs} +@ 1; x. 0}

interactive alen_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } -->
   sequent { <H> >- alen{'e} in int }

interactive alen_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- alen{tok2{'y}} ~ 0 }

(* A case split on two argument lists of one shape, through their left branches. *)
interactive decide_alen_sq :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   [wf] sequent { <H> >- 'X2 in list{BTerm} + unit } -->
   sequent { <H> >- decide{'X2; xs. length{'xs} +@ 1; x. 0} = decide{'X; xs. length{'xs} +@ 1; x. 0} in int } -->
   sequent { <H> >- all xs2: list{BTerm}. all xs: list{BTerm}. 'G2['xs2] ~ 'G['xs] } -->
   sequent { <H> >- decide{'X2; xs. 'G2['xs]; x. inr{it}} ~ decide{'X; xs. 'G['xs]; x. inr{it}} }

(* The fifth motive: the argument list's shape is the same on two token instances. *)
define unfold_renAl : renAl{'t} <-->
   all tau: list{BTerm{0} + (int + int)}. all tau2: list{BTerm{0} + (int + int)}.
   (length{'tau} = bdepth{'t} in int => (length{'tau2} = length{'tau} in int =>
      alen{substl{'t; map{y. tok2{'y}; 'tau2}}} = alen{substl{'t; map{y. tok2{'y}; 'tau}}} in int))

interactive renAl_var :
   [wf] sequent { <H> >- 'l in nat } -->
   [wf] sequent { <H> >- 'r in nat } -->
   sequent { <H> >- renAl{var{'l; 'r}} }

(* One more atom at the head of both argument lists. *)
interactive decide_alen_succ :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   [wf] sequent { <H> >- 'X2 in list{BTerm} + unit } -->
   sequent { <H> >- decide{'X2; xs. length{'xs} +@ 1; x. 0} = decide{'X; xs. length{'xs} +@ 1; x. 0} in int } -->
   sequent { <H> >- decide{'X2; xs. (length{'xs} +@ 1) +@ 1; x. 0} = decide{'X; xs. (length{'xs} +@ 1) +@ 1; x. 0} in int }

(* The node case of the argument-list shape. *)
interactive renAl_mk :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. renAl{'c}} } -->
   sequent { <H> >- renAl{mk_bterm{'d; 'op; 'st}} }

(* renEffa's motive at a binder-free kid of a node, from the node's own hypotheses (renRest_kid0's shape). *)
interactive renEffa_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'k in nat } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renEffa{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rEffa{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; 'n2; 'k} ~
      rEffa{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'n; 'k} }

(* The node case of the eff branch's argument-list body, across the renaming. *)
interactive renEffa_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renEffa{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renAl{'c}} } -->
   sequent { <H> >- renEffa{'rho; mk_bterm{'d; 'op; 'st}} }

(* Extending both token lists by one R-related pair keeps them R-related (a binder's token). *)
interactive rtokR_snoc :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- rtokR{'rho; append{'tau; cons{'y; nil}}; append{'tau2; cons{'y2; nil}}} }

(* The renaming motive at a kid under ONE binder of a node (nth{shape{op}; i} = 1): the kid is checked at n + 1 under the binder's token,
   y on the source side and y2 on the renamed side (tokR-related). The kid's dl and its injS are the caller's (each binder form builds its own). *)
interactive renP_kid1 'd 'op 'st 'y 'y2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl; 'n +@ 1} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2 +@ 1; map{x. 'rho 'x; 'dl}; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; tok2{'y2}}} ~
      tc2r{'m; 'n +@ 1; 'dl; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

(* renP_kid1 with the counter unchanged (lam checks its body at n, under its parameter's type token). *)
interactive renP_kid1z 'd 'op 'st 'y 'y2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'y2 in BTerm{0} + (int + int) } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- tokR{'rho; 'y; 'y2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; tok2{'y2}}} ~
      tc2r{'m; 'n; 'dl; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}} }

(* The renaming motive at a kid under TWO binders (fix's body: nth{shape{op}; i} = 2), counter unchanged; y1 y2 the source tokens, z1 z2
   the renamed ones, each pair tokR-related. *)
interactive renP_kid2z 'd 'op 'st 'y1 'y2 'z1 'z2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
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
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- tokR{'rho; 'y1; 'z1} } -->
   sequent { <H> >- tokR{'rho; 'y2; 'z2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; tok2{'z1}}; tok2{'z2}}} ~
      tc2r{'m; 'n; 'dl; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}} }

(* The let and eff branches' kid name lists: the occurrence filters commute with a renaming on which the two instances' occurrences agree. *)
interactive_rw lfilt2_cons : lfilt2{'e; 'h :: 't} <--> ifthenelse{occ2{'h; 'e}; 'h :: lfilt2{'e; 't}; lfilt2{'e; 't}}
interactive_rw lfiltn2_cons : lfiltn2{'e; 'h :: 't} <--> ifthenelse{occ2{'h; 'e}; lfiltn2{'e; 't}; 'h :: lfiltn2{'e; 't}}

interactive lfilt2_ren_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => occ2{'rho 'a; 'e2} = occ2{'a; 'e} in bool)) =>
      lfilt2{'e2; map{x. 'rho 'x; 'dl}} = map{x. 'rho 'x; lfilt2{'e; 'dl}} in list{int}) }

interactive lfiltn2_ren_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all dl: list{int}. ((all a: int. ("assert"{lmem{'a; 'dl}} => occ2{'rho 'a; 'e2} = occ2{'a; 'e} in bool)) =>
      lfiltn2{'e2; map{x. 'rho 'x; 'dl}} = map{x. 'rho 'x; lfiltn2{'e; 'dl}} in list{int}) }

(* A type position read true by no_cap (lam's and fix's annotations) is all type operators, so the two token instances are one
   term, and it carries no literal name or type token. *)
interactive ren_ty_sq :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'x in BTerm } -->
   sequent { <H> >- length{'tau2} = length{'tau} in int } -->
   sequent { <H> >- length{'tau} <= bdepth{'x} } -->
   sequent { <H> >- no_cap{substl{'x; map{y. tok2{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- substl{'x; map{y. tok2{'y}; 'tau2}} ~ substl{'x; map{y. tok2{'y}; 'tau}} }

interactive nc_nlt :
   [wf] sequent { <H> >- 'a in BTerm } -->
   sequent { <H> >- no_cap{'a} = btrue in bool } -->
   sequent { <H> >- nlt{'a} = btrue in bool }

(* The binder kids' injS: a last token with no occurrence of a adds none (occR's shape: induction on the nlt term, the kids by
   a map equation), so an occurrence in a kid's instance under a binder is an occurrence in the kid, hence in the node. *)
interactive occ2_snoc_kids :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all st: list{BTerm}. all sh: list{nat}. all d: nat. ((length{'tau} +@ 1) <= 'd =>
      (all2{'sh; 'st; x, y. ('d +@ 'x) = bdepth{'y} in int} =>
      (all_list{'st; c. ((length{'tau} +@ 1) <= bdepth{'c} => ("assert"{nlt{'c}} =>
         occ2{'a; substl{'c; map{z. tok2{'z}; append{'tau; 'y :: nil}}}} = occ2{'a; substl{'c; map{z. tok2{'z}; 'tau}}} in bool))} =>
      (all_list{'st; c. "assert"{nlt{'c}}} =>
      map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; append{'tau; 'y :: nil}}}; 'st}} =
         map{x. occ2{'a; 'x}; map{v. substl{'v; map{z. tok2{'z}; 'tau}}; 'st}} in list{bool})))) }

interactive occ2_snoc_aux :
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- occ2{'a; tok2{'y}} = bfalse in bool } -->
   sequent { <H> >- all x: BTerm. ((length{'tau} +@ 1) <= bdepth{'x} => ("assert"{nlt{'x}} =>
      occ2{'a; substl{'x; map{z. tok2{'z}; append{'tau; 'y :: nil}}}} = occ2{'a; substl{'x; map{z. tok2{'z}; 'tau}}} in bool)) }

(* injS over a smaller name set. *)
interactive injS_mono 'e 'dl 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   sequent { <H> >- injS{'rho; 'e; 'dl; 'n} } -->
   sequent { <H> >- all a: int. (inS{'a; 'e2; 'dl2; 'n2} => inS{'a; 'e; 'dl; 'n}) } -->
   sequent { <H> >- injS{'rho; 'e2; 'dl2; 'n2} }


(* An occurrence in a kid's instance is one in the node's instance (a node with nlt true is not a name). *)
interactive occ2_kid_inst 'd 'op 'st 'i :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- "assert"{occ2{'k; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}}} } -->
   sequent { <H> >- "assert"{occ2{'k; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}}} }

(* A kid under ONE binder (lam, fix's parameter, let, eff): its instance under the binder token y is injective on a name set the caller
   includes in the node's. A name of the kid's instance is a name of y or of the kid, hence of the node. *)
interactive injS_bind1 'd 'op 'st 'dl 'n :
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
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl2}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ('n2 <= 'a => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- injS{'rho; subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y}}; 'dl2; 'n2} }

(* A type token under a binder (lam, fix): related to itself, and naming no name. *)
interactive tokR_ty :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- nlt{'A} = btrue in bool } -->
   sequent { <H> >- tokR{'rho; inl{'A}; inl{'A}} }

interactive occ2_tvar_tok :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'A in BTerm{0} } -->
   sequent { <H> >- nlt{'A} = btrue in bool } -->
   sequent { <H> >- occ2{'a; tok2{inl{'A}}} ~ bfalse }

(* fix's first binder token is an arrow over its two annotations. *)
interactive no_cap_arrow :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'B in BTerm } -->
   sequent { <H> >- no_cap{'A} = btrue in bool } -->
   sequent { <H> >- no_cap{'B} = btrue in bool } -->
   sequent { <H> >- no_cap{ty_arrow{'A; 'B}} = btrue in bool }

(* A kid under TWO binders (fix's body): injS_bind1 with both tokens' names. *)
interactive injS_bind2 'd 'op 'st 'dl 'n :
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
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y1}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{'y2}}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl2}} => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- all a: int. ('n2 <= 'a => inS{'a; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n}) } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{'y1}}; tok2{'y2}}; 'dl2; 'n2} }

(* injS_bind2 at fix's two type tokens, with the empty name list and the node's counter (the premises discharged once). *)
interactive injS_bind2_ty 'd 'op 'st 'dl :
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
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- nlt{'A} = btrue in bool } -->
   sequent { <H> >- nlt{'B} = btrue in bool } -->
   sequent { <H> >- injS{'rho; subst{subst{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; tok2{inl{'A}}}; tok2{inl{'B}}}; nil; 'n} }

(* The prim branch's argument body reads its operator only through pty1 / pty, which give inr on both name tokens' operators. *)
interactive rArg_cv :
   sequent { <H> >- rArg{'e; cvar_op; 'n} ~ rArg{'e; capv_op; 'n} }

(* At a token head, the argument body across the renaming: tokR keeps a type token and sends a name token to a name token. *)
interactive rArg_tokop :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all p: Operator. rArg{'X2; 'p; 'n2} ~ rArg{'X; 'p; 'n} } -->
   sequent { <H> >- all y: BTerm{0} + (int + int). all z: BTerm{0} + (int + int). (tokR{'rho; 'y; 'z} =>
      dest_bterm{tok2{'z}; l, r. inr{it}; d1, p, st2. rArg{'X2; 'p; 'n2}} ~
      dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. rArg{'X; 'p; 'n}}) }

(* The prim branch's head: kid 0's operator, read across the renaming, feeds the argument body. *)
interactive renPrim0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- all p: Operator. rArg{'X2; 'p; 'n2} ~ rArg{'X; 'p; 'n} } -->
   sequent { <H> >- dest_bterm{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau2}}; l, r. inr{it}; d1, p, st2. rArg{'X2; 'p; 'n2}} ~
      dest_bterm{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}; l, r. inr{it}; d1, p, st2. rArg{'X; 'p; 'n}} }

(* renArg's motive at a binder-free kid of a node, from the node's own hypotheses (renRest_kid0's shape). *)
interactive renArg_kid0 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'p in Operator } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renArg{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; nil; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- rArg{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}; 'p; 'n2} ~
      rArg{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}; 'p; 'n} }

(* Dropping the live-name list from injS (its name set only shrinks). *)
interactive injS_nil 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- injS{'rho; 'e; 'dl; 'n} } -->
   sequent { <H> >- injS{'rho; 'e; nil; 'n} }


(* ret's name read: a token's cn2 is its name (either kind), and kid 0's cn2 moves by rho across the renaming. *)
interactive cn2_tok :
   sequent { <H> >- all y: BTerm{0} + (int + int). cn2{tok2{'y}} ~ nmo{'y} }

interactive cn2_ncv :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- bor{is_same_op{'op; cvar_op}; is_same_op{'op; capv_op}} = bfalse in bool } -->
   sequent { <H> >- cn2{mk_bterm{'d; 'op; 'st}} ~ inr{it} }

interactive cn2_ren 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{nth{'st; 0}} = btrue in bool } -->
   sequent { <H> >- cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau2}}} ~ omap{'rho; cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}}} }

(* A name ret reads from kid 0's instance occurs in that instance (kid 0 is nlt, so the name comes from a token). *)
interactive cn2_occ2 'd 'op 'st 'rho 'tau2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{nth{'st; 0}} = btrue in bool } -->
   sequent { <H> >- all k: int. (cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}} = inl{'k} in int + unit =>
      "assert"{occ2{'k; substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}}}) }

(* ret's body across the renaming, on variables: the name read moves by rho, the live list by map rho, and rho is injective
   between the read name and the live names. *)
interactive ret_ren :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- 'T2 ~ 'T } -->
   sequent { <H> >- all dl: list{int}. all o: int + unit.
      ((all k: int. ('o = inl{'k} in int + unit => all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int)))) =>
      decide{omap{'rho; 'o}; k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{map{x. 'rho 'x; 'dl}}; 'k}}; inl{ty_cap}; inr{it}};
         x. ifthenelse{beq_int{length{'dl}; 0}; 'T2; inr{it}}} ~
      decide{'o; k. ifthenelse{band{beq_int{length{'dl}; 1}; beq_int{hd{'dl}; 'k}}; inl{ty_cap}; inr{it}};
         x. ifthenelse{beq_int{length{'dl}; 0}; 'T; inr{it}}}) }

(* ret's injectivity premise from the node's injS: a name ret reads from kid 0's instance is in the kid's name set, as is every
   live name, so rho is injective between them. *)
interactive ret_inj 'd 'op 'st 'tau2 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 0 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all k: int. (cn2{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}} = inl{'k} in int + unit =>
      all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) }

interactive lfilt2_ren :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => occ2{'rho 'a; 'e2} = occ2{'a; 'e} in bool) } -->
   sequent { <H> >- lfilt2{'e2; map{x. 'rho 'x; 'dl}} ~ map{x. 'rho 'x; lfilt2{'e; 'dl}} }

interactive lfiltn2_ren :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'e2 in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} => occ2{'rho 'a; 'e2} = occ2{'a; 'e} in bool) } -->
   sequent { <H> >- lfiltn2{'e2; map{x. 'rho 'x; 'dl}} ~ map{x. 'rho 'x; lfiltn2{'e; 'dl}} }

(* The occurrence agreement a filter over a binder-free kid needs (let's lfilt2/lfiltn2 read kid 1): a live name occurs in the kid's
   renamed instance at rho a exactly when it occurs in the source instance, since rho is injective on the node's name set. *)
interactive occ_ren0 'd 'op 'n :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all a: int. ("assert"{lmem{'a; 'dl}} =>
      occ2{'rho 'a; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}} = occ2{'a; substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} in bool) }

interactive lmem_lfilt2_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all dl: list{int}. ("assert"{lmem{'a; lfilt2{'e; 'dl}}} => "assert"{lmem{'a; 'dl}}) }

interactive lmem_lfiltn2_aux :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all dl: list{int}. ("assert"{lmem{'a; lfiltn2{'e; 'dl}}} => "assert"{lmem{'a; 'dl}}) }

(* A name of the filtered set (at n + 1) is a name of the unfiltered one (at n). *)
interactive inS_lfilt2 'k :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- inS{'a; 'e; lfilt2{'k; 'dl}; 'n +@ 1} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* let's bound kid (kid 1, binder-free) across the renaming: it is checked at n + 1 under the live names it reads, lfilt2{kid; dl}. *)
interactive renP_let1 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; lfilt2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau2}}; map{x. 'rho 'x; 'dl}}; substl{nth{'st; 1}; map{y. tok2{'y}; 'tau2}}} ~
      tc2r{btrue; 'n +@ 1; lfilt2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl}; substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}} }

(* A cvar token pair across the renaming. *)
interactive tokR_cv :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'k2 in int } -->
   sequent { <H> >- 'rho 'k = 'k2 in int } -->
   sequent { <H> >- tokR{'rho; inr{inl{'k}}; inr{inl{'k2}}} }

(* let-cap's live list is lfiltn2{kid 1; dl} with the fresh n appended: each of its names is a name of the node's set at n. *)
interactive lmem_snoc_aux :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- all l: list{int}. ("assert"{lmem{'a; append{'l; 'n :: nil}}} => ("assert"{lmem{'a; 'l}} or 'n <= 'a)) }

interactive inS_lfiltn2c 'k :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- "assert"{lmem{'a; append{lfiltn2{'k; 'dl}; 'n :: nil}}} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* The name a cvar token carries is the fresh n, so it is in the node's name set at n. *)
interactive inS_cv :
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- all a: int. ("assert"{occ2{'a; tok2{inr{inl{'n}}}}} => inS{'a; 'e; 'dl; 'n}) }

(* let-cap's body (kid 2, one binder) across the renaming: checked at n + 1 under the fresh name's cvar token, its live names
   lfiltn2{kid 1; dl} with n appended (n2 = rho n on the renamed side). *)
interactive renP_letc 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 2} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau2}}; map{x. 'rho 'x; 'dl}}; 'n2 :: nil};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau2}}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl}; 'n :: nil};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* let's non-cap live list is lfiltn2{kid 1; dl}: each of its names is a name of the node's set at n. *)
interactive inS_lfiltn2 'k :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'k in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- "assert"{lmem{'a; lfiltn2{'k; 'dl}}} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* let's non-cap body (kid 2, one binder) across the renaming: the binder's token is the annotation's type token; the annotation
   (kid 0) reads as a type (ty_eq2{T; K0} is true), so it is one term on both instances. *)
interactive renP_letn 'd 'op 'st 'T :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 2} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'T in BTerm } -->
   sequent { <H> >- nth{shape{'op}; 0} = 0 in int } -->
   sequent { <H> >- ty_eq2{'T; substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}} = btrue in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau2}}; map{x. 'rho 'x; 'dl}};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau2}}; a_tvar{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau2}}}}} ~
      tc2r{btrue; 'n +@ 1; lfiltn2{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; 'dl};
         subst{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}; a_tvar{substl{nth{'st; 0}; map{y. tok2{'y}; 'tau}}}}} }

(* let across the renaming, on variables: the bound kid's answer o is shared (renP_let1 rewrites it first); the annotation test
   ty_eq2{t1; A} has one answer on both instances (tyR_r); then the cap arm by C2 ~ C and the non-cap arm by N2 ~ N, which
   holds where the annotation reads as a type (renP_letn). *)
interactive let_ren :
   [wf] sequent { <H> >- 'A in BTerm } -->
   [wf] sequent { <H> >- 'A2 in BTerm } -->
   sequent { <H> >- all t: BTerm. ty_eq2{'t; 'A2} = ty_eq2{'t; 'A} in bool } -->
   sequent { <H> >- 'C2 ~ 'C } -->
   sequent { <H>; t: BTerm; u: ty_eq2{'t; 'A} = btrue in bool >- 'N2 ~ 'N } -->
   sequent { <H> >- all o: BTerm{0} + unit.
      decide{'o; t1. ifthenelse{ty_eq2{'t1; 'A2}; ifthenelse{ty_eq2{'t1; ty_cap}; 'C2; 'N2}; inr{it}}; x. inr{it}} ~
      decide{'o; t1. ifthenelse{ty_eq2{'t1; 'A}; ifthenelse{ty_eq2{'t1; ty_cap}; 'C; 'N}; inr{it}}; x. inr{it}} }

(* rArg_tokop for any body G that reads one answer on both name-token operators (eff's kid 1). *)
interactive tokop_G :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- 'G[cvar_op] ~ 'G[capv_op] } -->
   sequent { <H> >- all y: BTerm{0} + (int + int). all z: BTerm{0} + (int + int). (tokR{'rho; 'y; 'z} =>
      dest_bterm{tok2{'z}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~
      dest_bterm{tok2{'y}; l, r. inr{it}; d1, p, st2. 'G['p]}) }

(* eff's operator kid (kid 1, binder-free) read across the renaming: renPrim0 at kid 1 with any such body. *)
interactive renEff1 'd 'op 'st 'rho :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 1 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- all p: Operator. 'G2['p] ~ 'G['p] } -->
   sequent { <H> >- 'G[cvar_op] ~ 'G[capv_op] } -->
   sequent { <H> >- dest_bterm{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau2}}; l, r. inr{it}; d1, p, st2. 'G2['p]} ~
      dest_bterm{substl{nth{'st; 1}; map{y. tok2{'y}; 'tau}}; l, r. inr{it}; d1, p, st2. 'G['p]} }

(* A token's argument list reads inr (its operator is tvar, cvar or capv, never nil or cons). *)
interactive argl_tok :
   [wf] sequent { <H> >- 'y in BTerm{0} + (int + int) } -->
   sequent { <H> >- Virl2_typing!argl{tok2{'y}} ~ inr{it} }


(* eff's name read: the head argument of kid 2's list moves by rho across the renaming (cn2_ren at the list's cons node). *)
interactive cnhd_ren 'd 'op 'st 'tau 'tau2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'xs2 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{nth{'st; 2}} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau2}}} ~ inl{'xs2} } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}} ~ inl{'xs} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- cn2{hd{'xs2}} ~ omap{'rho; cn2{hd{'xs}}} }

(* eff's name read occurs in kid 2's instance (for injS): cn2_occ2 at the list's cons node, then occ2_kid_inst. Premises are
   cnhd_ren's, so the two share one drive skeleton. *)
interactive cnhd_occ2 'd 'op 'st 'rho 'tau2 'xs2 :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   [wf] sequent { <H> >- 'xs2 in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{nth{'st; 2}} = btrue in bool } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau2}}} ~ inl{'xs2} } -->
   sequent { <H> >- Virl2_typing!argl{substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}} ~ inl{'xs} } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      "assert"{occ2{'k; substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}}}) }

(* A name in dl @ [n] is in inS's set (eff's alloc body: the new name is the snoc'd n). *)
interactive inS_snoc :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- "assert"{lmem{'a; append{'dl; 'n :: nil}}} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* eff-alloc's body (kid 3, one binder) across the renaming: checked at n + 1 under the fresh name's cvar token, live names
   dl with n appended (n2 = rho n on the renamed side). Premises are renP_letc's with kid 3 for kid 2. *)
interactive renP_effa 'd 'op 'st :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{map{x. 'rho 'x; 'dl}; 'n2 :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau2}}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{'dl; 'n :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* A name in dl2 @ [n] is in inS's set when dl2's names are dl's (eff's store body: dl2 = lrem k dl). *)
interactive inS_snoc2 'dl2 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   sequent { <H> >- "assert"{lmem{'a; append{'dl2; 'n :: nil}}} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* eff's cvar body (alloc dl2 = dl, store dl2 = lrem k dl) (kid 3, one binder) across the renaming: checked at n + 1 under the fresh name's cvar token, live names
   dl with n appended (n2 = rho n on the renamed side). Premises are renP_letc's with kid 3 for kid 2. *)
interactive renP_effc 'd 'op 'st 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; append{map{x. 'rho 'x; 'dl2}; 'n2 :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau2}}; a_cvar{'n2}}} ~
      tc2r{btrue; 'n +@ 1; append{'dl2; 'n :: nil};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_cvar{'n}}} }

(* A name in a sublist dl2 of dl is in inS's set (eff's load/free bodies: dl2 = dl, lrem k dl). *)
interactive inS_sub 'dl2 :
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   sequent { <H> >- "assert"{lmem{'a; 'dl2}} } -->
   sequent { <H> >- inS{'a; 'e; 'dl; 'n} }

(* eff's tvar body (load: Y = ty_int, dl2 = dl; free: Y = ty_unit, dl2 = lrem k dl) (kid 3, one binder) across the renaming: checked at n + 1 under the fresh name's cvar token, live names
   dl with n appended (n2 = rho n on the renamed side). Premises are renP_letc's with kid 3 for kid 2. *)
interactive renP_efft 'd 'op 'st 'dl :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 3 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 1} = 0 in int } -->
   sequent { <H> >- nth{shape{'op}; 3} = 1 in int } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all j: nat. 'rho ('n +@ 'j) = 'n2 +@ 'j in int } -->
   [wf] sequent { <H> >- 'dl2 in list{int} } -->
   sequent { <H> >- all b: int. ("assert"{lmem{'b; 'dl2}} => "assert"{lmem{'b; 'dl}}) } -->
   [wf] sequent { <H> >- 'Y in BTerm{0} } -->
   sequent { <H> >- tyop{'Y} = btrue in bool } -->
   sequent { <H> >- tc2r{btrue; 'n2 +@ 1; map{x. 'rho 'x; 'dl2};
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau2}}; a_tvar{'Y}}} ~
      tc2r{btrue; 'n +@ 1; 'dl2;
         subst{substl{nth{'st; 3}; map{y. tok2{'y}; 'tau}}; a_tvar{'Y}}} }

(* A name of lrem k dl is a name of dl (the subset premise of renP_effc / renP_efft for store and free). *)
interactive lmem_lrem_aux :
   [wf] sequent { <H> >- 'k in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all dl: list{int}. ("assert"{lmem{'a; lrem{'k; 'dl}}} => "assert"{lmem{'a; 'dl}}) }

(* renAl's motive at a binder-free kid of a node: the two token instances' argument lists have one shape (renEffa_kid0's form). *)
interactive renAl_kid0 'd 'op 'st :
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 'i < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 'i} = 0 in int } -->
   sequent { <H> >- all_list{'st; c. renAl{'c}} } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- length{'tau2} = 'd in int } -->
   sequent { <H> >- alen{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau2}}} = alen{substl{nth{'st; 'i}; map{y. tok2{'y}; 'tau}}} in int }

(* decide_alen_sq with the case equations: the two argument lists' left branches, each knowing which list it is. *)
interactive decide_alen_sq2 :
   [wf] sequent { <H> >- 'X in list{BTerm} + unit } -->
   [wf] sequent { <H> >- 'X2 in list{BTerm} + unit } -->
   sequent { <H> >- decide{'X2; xs. length{'xs} +@ 1; x. 0} = decide{'X; xs. length{'xs} +@ 1; x. 0} in int } -->
   sequent { <H>; xs2: list{BTerm}; e2: 'X2 ~ inl{'xs2}; xs: list{BTerm}; e: 'X ~ inl{'xs} >- 'G2['xs2] ~ 'G['xs] } -->
   sequent { <H> >- decide{'X2; xs. 'G2['xs]; x. inr{it}} ~ decide{'X; xs. 'G['xs]; x. inr{it}} }

(* eff's injectivity premise from the node's injS (ret_inj at kid 2): a name read from the head of kid 2's argument list
   occurs in the kid's instance (cnhd_occ2), so rho is injective between it and every live name. *)
interactive eff_inj 'd 'op 'st 'tau 'tau2 'n 'xs :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   [wf] sequent { <H> >- 'tau in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'tau2 in list{BTerm{0} + (int + int)} } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'xs in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- 2 < length{'st} } -->
   sequent { <H> >- nth{shape{'op}; 2} = 0 in int } -->
   sequent { <H> >- length{'tau} = 'd in int } -->
   sequent { <H> >- rtokR{'rho; 'tau; 'tau2} } -->
   sequent { <H> >- nlt{mk_bterm{'d; 'op; 'st}} = btrue in bool } -->
   sequent { <H> >- injS{'rho; substl{mk_bterm{'d; 'op; 'st}; map{y. tok2{'y}; 'tau}}; 'dl; 'n} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      "assert"{occ2{'k; substl{nth{'st; 2}; map{y. tok2{'y}; 'tau}}}}) } -->
   sequent { <H> >- 1 <= length{'xs} } -->
   sequent { <H> >- all k: int. (cn2{hd{'xs}} = inl{'k} in int + unit =>
      all a: int. ("assert"{lmem{'a; 'dl}} => ('rho 'a = 'rho 'k in int => 'a = 'k in int))) }

(* The node case of the Tait induction for the renaming lemma (srcP_mk's shape, with the five motives). *)
interactive renP_mk :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'd in nat } -->
   [wf] sequent { <H> >- 'op in Operator } -->
   [wf] sequent { <H> >- 'st in list{BTerm} } -->
   sequent { <H> >- compatible_shapes{'d; shape{'op}; 'st} } -->
   sequent { <H> >- all_list{'st; c. renP{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renArg{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renRest{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renEffa{'rho; 'c}} } -->
   sequent { <H> >- all_list{'st; c. renAl{'c}} } -->
   sequent { <H> >- renP{'rho; mk_bterm{'d; 'op; 'st}} }

(* The renaming lemma's Tait induction: the five motives hold on every term. *)
interactive ren_tait :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 't in BTerm } -->
   sequent { <H> >- renP{'rho; 't} & renArg{'rho; 't} & renRest{'rho; 't} & renEffa{'rho; 't} & renAl{'t} }

(* The renaming lemma: on a closed, label-free term, renaming the live names and shifting the fresh counter by an
   injective rho commutes with the runtime checker. *)
interactive tc2r_ren :
   [wf] sequent { <H> >- 'rho in int -> int } -->
   [wf] sequent { <H> >- 'e in BTerm } -->
   [wf] sequent { <H> >- 'm in bool } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'n2 in int } -->
   [wf] sequent { <H> >- 'dl in list{int} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- nlt{'e} = btrue in bool } -->
   sequent { <H> >- injS{'rho; 'e; 'dl; 'n} } -->
   sequent { <H> >- all i: nat. 'rho ('n +@ 'i) = 'n2 +@ 'i in int } -->
   sequent { <H> >- tc2r{'m; 'n2; map{x. 'rho 'x; 'dl}; 'e} ~ tc2r{'m; 'n; 'dl; 'e} }
