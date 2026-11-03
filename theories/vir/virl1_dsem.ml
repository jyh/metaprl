(*
 * O95 VIR L1, the MetaPRL arm, OBJECT-L1 s6 (plan group E, second half):
 * SEMANTIC TYPE SOUNDNESS.  A closed, well-formed term of type tau denotes a
 * partial value of type tau: den{e} in bar{vty{tau}}.  By fix_intro at the
 * dependent type x: texp -> bar{vty{tyof{x}}}; its side condition is
 * adm_fun + adm_bar + adm{vty{t}}, and vty{t} is a predicate subset of
 * L1Lang{sig1}, a subtype of BTerm,
 * so this module is the first consumer of adm_bterm_sub (itt_bar_bset),
 * UNCOUNTED until a non-author refuter pass reads that rule.
 * The subsets are conditional conjunctions (cand) so each conjunct is a type
 * under the ones before it: tc{_; v} is typed only on BTerm{0}.
 *)
extends Virl1_dent
extends Itt_bar_bset

open Basic_tactics

(* The closed values of type t. *)
define unfold_vty : vty{'t} <-->
   { v: L1Lang{sig1} | "cand"{bdepth{'v} = 0 in int; "cand"{is_val{'v} = btrue in bool;
       "cand"{tyok{'v} = btrue in bool; tc{bfalse; 'v} = inl{'t} in BTerm{0} + unit}}} }

(* The type the checker gives a closed term (any default where it fails). *)
define unfold_tyof : tyof{'e} <--> decide{tc{btrue; 'e}; t. 't; u. ty_int}

(* The closed, well-formed, typed terms. *)
define unfold_texp : texp <-->
   { e: L1Lang{sig1} | "cand"{bdepth{'e} = 0 in int; "cand"{tyok{'e} = btrue in bool;
       tc{btrue; 'e} = inl{tyof{'e}} in BTerm{0} + unit}} }

interactive vty_wf {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- "type"{vty{'t}} }

(* The first consumer of adm_bterm_sub. *)
interactive vty_adm {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- adm{vty{'t}} }

interactive tyof_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   sequent { <H> >- tyof{'e} in BTerm{0} }

interactive texp_wf {| intro [] |} :
   sequent { <H> >- "type"{texp} }

(* The motive of the fixpoint induction is admissible. *)
interactive dsem_adm :
   sequent { <H> >- adm{x: texp -> bar{vty{tyof{'x}}}} }

interactive vty_sub {| intro [] |} :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- vty{'t} subtype BTerm }

(* A value of type t is a partial value of type t. *)
interactive vty_bar :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 'v in vty{'t} } -->
   sequent { <H> >- 'v in bar{vty{'t}} }

(* Divergence has every type. *)
interactive tbot_bar :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- l1bot in bar{vty{'t}} }

(* An atom the checker types at t denotes a partial value of type t (the ret clause's body). *)
interactive atom_vty 'a :
   [wf] sequent { <H> >- 'a in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'a} = 0 in int } -->
   sequent { <H> >- tyok{'a} = btrue in bool } -->
   sequent { <H> >- tc{bfalse; 'a} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- decide{aeval{'a}; v. 'v; x. l1bot} in bar{vty{'t}} }

(* What a value of type t carries. *)
interactive vty_elim 't :
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- 'v in vty{'t} } -->
   sequent { <H> >- 'v in L1Lang{sig1} & (bdepth{'v} = 0 in int & (is_val{'v} = btrue in bool &
      (tyok{'v} = btrue in bool & tc{bfalse; 'v} = inl{'t} in BTerm{0} + unit))) }

(* The type the checker gives, when it gives one. *)
interactive tyof_sq :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- tyof{'e} ~ 't }

(* The partial meaning, applied to a closed tyok term the checker types at t. *)
interactive tapp 't :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 't in BTerm{0} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'t} in BTerm{0} + unit } -->
   sequent { <H> >- 'E 'e in bar{vty{'t}} }

(* Phi's clauses at their types (premises as the sound_X rules). *)
interactive tphi_ret 'st :
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{ret_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; ret_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; ret_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v. 'v; x. l1bot} in bar{vty{'tau}} }

interactive tphi_let 'st :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{let_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; let_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; let_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- weak_dest_terms{'E hd{tl{'st}}; 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}; y. 'E subst{hd{tl{tl{'st}}}; 'E hd{tl{'st}}}} in bar{vty{'tau}} }

interactive tphi_if 'st :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{if_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; if_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; if_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- decide{aeval{hd{'st}}; v. ifthenelse{is_true{'v}; 'E hd{tl{'st}}; ifthenelse{is_false{'v}; 'E hd{tl{tl{'st}}}; l1bot}}; x. l1bot} in bar{vty{'tau}} }

(* The app clause's last step is app_val with the meaning in place of inl. *)
interactive app_den_sq :
   [wf] sequent { <H> >- 'u in BTerm } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- dest_bterm{'u; l2, r2. l1bot; d2, op2, st2.
      ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'w};
      ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'u}; 'w}; l1bot}}}
      ~ decide{app_val{'u; 'w}; e. 'E 'e; x. l1bot} }

interactive tphi_app 'st :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- mk_bterm{0; app_op; 'st} in L1Lang{sig1} } -->
   [wf] sequent { <H> >- 'st in list{L1Lang{sig1}} } -->
   sequent { <H> >- compatible_shapes{0; shape{app_op}; 'st} } -->
   sequent { <H> >- tyok{mk_bterm{0; app_op; 'st}} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; mk_bterm{0; app_op; 'st}} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- decide{aeval{hd{'st}}; f. decide{aeval{hd{tl{'st}}}; v.
            dest_bterm{'f; l2, r2. l1bot; d2, op2, st2.
               ifthenelse{is_same_op{'op2; lam_op}; 'E subst{hd{tl{'st2}}; 'v};
               ifthenelse{is_same_op{'op2; fix_op}; 'E subst{subst{hd{tl{tl{'st2}}}; 'f}; 'v};
               l1bot}}};
            x. l1bot}; x. l1bot} in bar{vty{'tau}} }

interactive texp_elim :
   sequent { <H> >- 'e in texp } -->
   sequent { <H> >- 'e in L1Lang{sig1} & (bdepth{'e} = 0 in int & (tyok{'e} = btrue in bool &
      tc{btrue; 'e} = inl{tyof{'e}} in BTerm{0} + unit)) }

(* Phi at a stated type. *)
interactive tphi_tau 'tau :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- l1phi{'E; 'e} in bar{vty{'tau}} }

(* Phi maps a typed partial meaning to a typed partial meaning. *)
interactive tphi_wf :
   [wf] sequent { <H> >- 'E in bar{x: texp -> bar{vty{tyof{'x}}}} } -->
   [wf] sequent { <H> >- 'e in texp } -->
   sequent { <H> >- l1phi{'E; 'e} in bar{vty{tyof{'e}}} }

interactive dsem_type :
   sequent { <H> >- "type"{x: texp -> bar{vty{tyof{'x}}}} }

(* The least fixed point is a typed partial meaning (fix_intro; side condition dsem_adm, on adm_bterm_sub). *)
interactive den_tfix :
   sequent { <H> >- fix{E. lambda{e. l1phi{'E; 'e}}} in bar{x: texp -> bar{vty{tyof{'x}}}} }

(* OBJECT-L1 s6, SEMANTIC TYPE SOUNDNESS: a closed tyok term of type tau denotes a partial value of type tau. *)
interactive den_typed 'tau :
   [wf] sequent { <H> >- 'e in L1Lang{sig1} } -->
   sequent { <H> >- bdepth{'e} = 0 in int } -->
   sequent { <H> >- tyok{'e} = btrue in bool } -->
   [wf] sequent { <H> >- 'tau in BTerm{0} } -->
   sequent { <H> >- tc{btrue; 'e} = inl{'tau} in BTerm{0} + unit } -->
   sequent { <H> >- den{'e} in bar{vty{'tau}} }
