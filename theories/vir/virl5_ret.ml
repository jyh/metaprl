(*
 * O95 VIR L5, the MetaPRL arm: return triples (rows 581-582).  A callee-position term B is judged by rtriple5:
 * its runs never fault before they stop, and every stop is an e_retl whose read (retlv5: the value and the
 * capability, as l5step's retl clause reads them) satisfies R.  triple5_call1 is the call1 frame rule (the
 * analogue of triple5_let); rtriple5_tail is TAIL TRANSPARENCY for a tail-return frame.
 *
 * Row 581 as first written (triple5{P; G[B]; Q} => triple5{P; G[F_tail[B]]; Q} for any call1 frame G) is FALSE
 * when a run of B stops at a lam1/fix1 value: G enters it with G's argument and capability, F_tail with its own.
 * rtriple5 excludes that stop, and the frame rule plus the tail rule give the transparency used by the loops.
 *)
extends Virl5_frame

open Basic_tactics

(* The read of a returned e_retl{w; [k]} (l5step's retl clause at one capability): the value and the capability. *)
define unfold_rv5 : rv5{'w; 'k} <-->
   decide{aeval5{'w}; v. decide{aeval2{'k}; kv. decide{capval{'kv}; k1. inl{('v, 'k1)}; x. inr{it}}; x. inr{it}}; x. inr{it}}

interactive rv5_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   sequent { <H> >- rv5{'w; 'k} in (BTerm{0} * BTerm{0}) + unit }

interactive retl1_0_wf {| intro [] |} :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   sequent { <H> >- e_retl{'w; args_cons{'k; args_nil}} in BTerm{0} }

(* A return run from c0: no fault before a stop; every stop is a returned e_retl{w; [k]} whose read satisfies R in a
 * frame of sf. *)
define unfold_rtrun5 : rtrun5{'c0; 'sf; 'R} <-->
   ((all c: BTerm{0} * Store. (reach5{'c0; 'c} => stop5{fst{'c}} = bfalse in bool => "not"{is_fault5{'c} = btrue in bool})) &
    (all c: BTerm{0} * Store. (reach5{'c0; 'c} => stop5{fst{'c}} = btrue in bool =>
       exst w: BTerm{0}. exst k: BTerm{0}. (fst{'c} = e_retl{'w; args_cons{'k; args_nil}} in BTerm{0} &
          exst s1: Store. (st_union{snd{'c}; 's1; 'sf} & decide{rv5{'w; 'k}; p. holds{'R 'p; 's1}; x. void})))))

define unfold_rtriple5 : rtriple5{'P; 'e; 'R} <-->
   (all sf: Store. all s: Store. all s0: Store.
      (holds{'P; 's} => st_union{'s0; 's; 'sf} => store_ok{'s0} => rtrun5{('e, 's0); 'sf; 'R}))

interactive rtrun5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c0 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- rtrun5{'c0; 'sf; 'R} Type }

interactive rtriple5_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} Type }

interactive rtriple5_elim 'P 's :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- st_union{'s0; 's; 'sf} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- rtrun5{('e, 's0); 'sf; 'R} }

interactive rtriple5_intro :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >- rtrun5{('e, 's0); 'sf; 'R} } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} }

(* Equality in a closed value-or-unit is a squiggle (virl2_cons's sum1_sq, restated: that module is not imported). *)
interactive sum0_sq :
   [wf] sequent { <H> >- 'x in BTerm{0} + unit } -->
   sequent { <H> >- 'x = 'y in BTerm{0} + unit } -->
   sequent { <H> >- 'x ~ 'y }

interactive sum2_sq :
   [wf] sequent { <H> >- 'x in (BTerm{0} * BTerm{0}) + unit } -->
   sequent { <H> >- 'x = 'y in (BTerm{0} * BTerm{0}) + unit } -->
   sequent { <H> >- 'x ~ 'y }

(* A call1 frame at a returned e_retl{w; [k]} steps to its continuation at the read (v, k1) = rv5{w; k}. *)
interactive call1_rv_step :
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H>; v1: BTerm{0}; k2: BTerm{0} >- 'e2['v1; 'k2] in BTerm{0} } -->
   sequent { <H> >- l5step{(e_call1{'ty; e_retl{'w; args_cons{'k; args_nil}}; 'av; 'kv; x, y. 'e2['x; 'y]}, 's)} =
      decide{rv5{'w; 'k}; p. inl{(subst{subst{bind{x. bind{y. 'e2['x; 'y]}}; fst{'p}}; snd{'p}}, 's)}; x. inr{it}}
      in (BTerm{0} * Store) + unit }

(* A call1 frame is never a stop of an enclosing call1 frame. *)
interactive_rw stop5_call1 :
   stop5{e_call1{'ty; 'e1; 'av; 'kv; x, y. 'e2['x; 'y]}} <--> bfalse

(* A returned e_retl is a stop, and alone it does not step. *)
interactive_rw stop5_retl_t :
   stop5{e_retl{'w; 'ds}} <--> btrue

interactive_rw step5_retl :
   l5step{(e_retl{'w; 'ds}, 's)} <--> inr{it}

(* A configuration that is not terminal and does not step reaches only itself. *)
interactive reach5_stuck :
   [wf] sequent { <H> >- 'c in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   sequent { <H> >- is_terminal{fst{'c}} = bfalse in bool } -->
   sequent { <H> >- l5step{'c} = inr{it} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach5{'c; 'd} } -->
   sequent { <H> >- 'd = 'c in BTerm{0} * Store }

(* THE CALL1 FRAME RULE (virl5_rules' let5_nofault1 / let5_phase2 / triple5_let at a call1 frame). *)
interactive call5_nofault1 'R 'e1 's0 'sf :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k: BTerm{0} >- 'e2['v; 'k] in BTerm{0} } -->
   sequent { <H> >- rtrun5{('e1, 's0); 'sf; 'R} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- "not"{is_fault5{(e_call1{'ty; fst{'c1}; 'av; 'kv; x, y. 'e2['x; 'y]}, snd{'c1})} = btrue in bool} }

interactive call5_phase2 'R 'e1 's0 'c1 'ty 'av 'kv bind{x, y. 'e2['x; 'y]} :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k: BTerm{0} >- 'e2['v; 'k] in BTerm{0} } -->
   sequent { <H> >- rtrun5{('e1, 's0); 'sf; 'R} } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0} >- triple5{'R ('v, 'k); 'e2['v; 'k]; 'Q} } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- stop5{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_call1{'ty; fst{'c1}; 'av; 'kv; x, y. 'e2['x; 'y]}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- trun5{'c2; 'sf; 'Q} }

interactive triple5_call1 'R :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, y. 'e2['x; 'y]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0}; k: BTerm{0} >- 'e2['v; 'k] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm -> Assn } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- rtriple5{'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0} >- triple5{'R ('v, 'k); 'e2['v; 'k]; 'Q} } -->
   sequent { <H> >- triple5{'P; e_call1{'ty; 'e1; 'av; 'kv; x, y. 'e2['x; 'y]}; 'Q} }

(* After its body stops, a tail-return frame steps once to a returned e_retl of the read, which is stuck: so every
 * configuration reached after the step is that e_retl, with R at the read. *)
interactive tail_ret 'e1 's0 'c2 'ty 'av 'kv :
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'c1 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'c2 in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'd in BTerm{0} * Store } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, d1. e_retl{'x; args_cons{'d1; args_nil}}} in BTerm{0} } -->
   sequent { <H> >- rtrun5{('e1, 's0); 'sf; 'R} } -->
   sequent { <H> >- reach5{('e1, 's0); 'c1} } -->
   sequent { <H> >- stop5{fst{'c1}} = btrue in bool } -->
   sequent { <H> >- l5step{(e_call1{'ty; fst{'c1}; 'av; 'kv; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}, snd{'c1})} = inl{'c2} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- reach5{'c2; 'd} } -->
   sequent { <H> >- exst v1: BTerm{0}. exst k1: BTerm{0}. exst s1: Store.
      ('d = (e_retl{'v1; args_cons{'k1; args_nil}}, snd{'c1}) in BTerm{0} * Store & st_union{snd{'c1}; 's1; 'sf} & holds{'R ('v1, 'k1); 's1}) }

(* TAIL TRANSPARENCY (row 581): a tail-return frame returns what its body returns, read once more, so a return
 * triple survives the frame when R holds only of READ-STABLE pairs (rv5 of the pair is the pair: a value and a capv).
 * Every return in the library is of this kind; the premise is paid where R is concrete. *)
interactive rtriple5_tail :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_call1{'ty; 'z; 'av; 'kv; x, d1. e_retl{'x; args_cons{'d1; args_nil}}} in BTerm{0} } -->
   sequent { <H>; v: BTerm{0}; k: BTerm{0}; s: Store; holds{'R ('v, 'k); 's} >- rv5{'v; 'k} = inl{('v, 'k)} in (BTerm{0} * BTerm{0}) + unit } -->
   sequent { <H> >- rtriple5{'P; 'e1; 'R} } -->
   sequent { <H> >- rtriple5{'P; e_call1{'ty; 'e1; 'av; 'kv; x, d1. e_retl{'x; args_cons{'d1; args_nil}}}; 'R} }

(* THE RETURN-TRIPLE STEP KIT (row 582): one step of a callee-position term, and a bare returned e_retl. *)
interactive_rw stop5_if :
   stop5{e_if{'a; 'e1; 'e2}} <--> bfalse

interactive_rw stop5_eff :
   ('o in Operator) --> stop5{e_eff{'ty; 'o; 'al; x. 'e['x]}} <--> bfalse

interactive rtriple5_gstep :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- stop5{'e} = bfalse in bool } -->
   sequent { <H>; sf: Store; s: Store; s0: Store; holds{'P; 's}; st_union{'s0; 's; 'sf}; store_ok{'s0} >-
      exst c1: BTerm{0} * Store. (l5step{('e, 's0)} = inl{'c1} in (BTerm{0} * Store) + unit & rtrun5{'c1; 'sf; 'R}) } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} }

interactive rtriple5_step 'e1 :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- stop5{'e} = bfalse in bool } -->
   sequent { <H>; s: Store >- l5step{('e, 's)} = inl{('e1, 's)} in (BTerm{0} * Store) + unit } -->
   sequent { <H> >- rtriple5{'P; 'e1; 'R} } -->
   sequent { <H> >- rtriple5{'P; 'e; 'R} }

(* A bare returned e_retl{w; [k]} is stuck: its one stop is itself, so its triple is R at the read in the pre's store. *)
interactive rtriple5_ret :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'k in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in (BTerm * BTerm) -> Assn } -->
   sequent { <H>; s: Store; holds{'P; 's} >- decide{rv5{'w; 'k}; p. holds{'R 'p; 's}; x. void} } -->
   sequent { <H> >- rtriple5{'P; e_retl{'w; args_cons{'k; args_nil}}; 'R} }


(* triple5_store over return triples (its proof is triple5_store's, through rtriple5_gstep). *)
interactive rtriple5_store 'n 'w :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'R in Assn } -->
   [wf] sequent { <H> >- 'RR in (BTerm * BTerm) -> Assn } -->
   sequent { <H> >- 0 <= 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- rtriple5{star{pto{'p +@ 'i; 'v}; star{rpiece{'p; 'n}; 'R}}; 'e[capv{'p}]; 'RR} } -->
   sequent { <H> >- rtriple5{star{pto{'p +@ 'i; 'w}; star{rpiece{'p; 'n}; 'R}};
      e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{venc{'i}; args_cons{venc{'v}; args_nil}}}; x. 'e['x]}; 'RR} }
