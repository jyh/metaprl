(*
 * O95 VIR L4, the MetaPRL arm: the triple WITH LOCK KNOWLEDGE (DECLARATIONS-L4 F17, declared before this module).
 * virl4_tri's safe4 with a knowledge g carried: g lists lock IDENTITIES (id, base, length, invariant index), tied at every
 * step to the real lock table (ktie), never shrinking along a step.  safe4K is Kripke in g: each step is checked in every
 * tied world extending g (F17's second amendment), so safety is monotone in g.  Assertions read g; satisfaction is up-closed
 * in g by construction (holdsK).  virl4_tri and virl4_rules are not edited; this is a separate module pair.
 *)
extends Virl4_rules

open Basic_tactics
open Itt_squiggle

(* A knowledge entry is (l, (p, (n, i))): lock id, region base, region length, invariant index. *)
define unfold_KEnt : KEnt <--> int * (int * (int * int))
define unfold_Know : Know <--> list{KEnt}
define unfold_AssnK : AssnK <--> (Know -> Assn)

(* g0 is within g: every entry of g0 is an entry of g. *)
define unfold_ksub : ksub{'g0; 'g} <--> (all x: KEnt. (mem{'x; 'g0; KEnt} => mem{'x; 'g; KEnt}))

(* The tie to the real table: each entry's base and index are the table's columns, its held cell is 0 or 1 (F17's third
 * amendment), and a free lock's length is the pool's. *)
define unfold_ktie : ktie{'g; 'k; 'si} <-->
   ((all l: int. all p: int. all n: int. all i: int. (mem{('l, ('p, ('n, 'i))); 'g; KEnt} =>
      (lget{fst{'k}; 'l} = inl{'p} in int + unit & lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit &
       (lget{fst{snd{'k}}; 'l} = inl{0} in int + unit or lget{fst{snd{'k}}; 'l} = inl{1} in int + unit) &
       (lkfree{'k; 'l} => lget{st_r{'si}; 'p} = inl{'n} in int + unit)))) &
    (all l: int. all p: int. all n: int. all i: int. all p2: int. all n2: int. all i2: int.
       (mem{('l, ('p, ('n, 'i))); 'g; KEnt} => mem{('l, ('p2, ('n2, 'i2))); 'g; KEnt} => 'n = 'n2 in int)))

(* Satisfaction, up-closed in the knowledge. *)
define unfold_holdsK : holdsK{'P; 'g; 's} <--> (exst g0: Know. (ksub{'g0; 'g} & holds{'P 'g0; 's}))

(* The step-indexed safety with knowledge, as a function of (e, s, g) by ind on n. *)
define unfold_safe4K : safe4K{'n; 'e; 's; 'g; 'J; 'Q} <-->
   (ind{'n; lambda{e. lambda{s. lambda{g. "true"}}}; m, r. lambda{e. lambda{s. lambda{g.
      ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void}) &
       (all sf: Store. all si: Store. all s0: Store. all k: Locks.
          (invs{'J; 'k; 'si} => all gw: Know. (ksub{'g; 'gw} => ktie{'gw; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
             ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
              (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
                 exst s1: Store. exst si1: Store. exst g1: Know.
                    (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & ('r fst{'c} 's1 'g1)))))))))}}}} 'e 's 'g)

define unfold_triple4K : triple4K{'J; 'P; 'e; 'Q} <-->
   (all n: nat. all s: Store. all g: Know. (holdsK{'P; 'g; 's} => safe4K{'n; 'e; 's; 'g; 'J; 'Q}))

(* Star on the store part, each side up-closed on its own then joined at the same knowledge (F17 amendment). *)
define unfold_starK : starK{'P; 'R} <-->
   lambda{g. lambda{s. exst s1: Store. exst s2: Store. (st_union{'s; 's1; 's2} & holdsK{'P; 'g; 's1} & holdsK{'R; 'g; 's2})}}

(* The embedding of L2's assertions: constant in the knowledge. *)
define unfold_liftK : liftK{'P} <--> lambda{g. 'P}

(* The lock rules' store pieces (LOCK-PLAN): a region's part of a store and the rest, by FILTERS (every match, not the first). *)
define unfold_hkeep : hkeep{'h; 'p; 'n} <-->
   list_ind{'h; nil; c, t, r. ifthenelse{band{le_bool{'p; fst{'c}}; lt_bool{fst{'c}; 'p +@ 'n}}; 'c :: 'r; 'r}}
define unfold_rkeep : rkeep{'l; 'p} <--> list_ind{'l; nil; c, t, r. ifthenelse{beq_int{fst{'c}; 'p}; 'c :: 'r; 'r}}
define unfold_rdrop : rdrop{'l; 'p} <--> list_ind{'l; nil; c, t, r. ifthenelse{beq_int{fst{'c}; 'p}; 'r; 'c :: 'r}}

(* Their one-step reductions (as virl2_stok's hfree_nil / hfree_cons), so reduceC walks them. *)
interactive_rw hkeep_nil {| reduce |} : hkeep{nil; 'p; 'n} <--> nil
interactive_rw hkeep_cons {| reduce |} : hkeep{('k, 'w) :: 't; 'p; 'n} <-->
   ifthenelse{band{le_bool{'p; 'k}; lt_bool{'k; 'p +@ 'n}}; ('k, 'w) :: hkeep{'t; 'p; 'n}; hkeep{'t; 'p; 'n}}
interactive_rw rkeep_nil {| reduce |} : rkeep{nil; 'p} <--> nil
interactive_rw rkeep_cons {| reduce |} : rkeep{('k, 'w) :: 't; 'p} <--> ifthenelse{beq_int{'k; 'p}; ('k, 'w) :: rkeep{'t; 'p}; rkeep{'t; 'p}}
interactive_rw rdrop_nil {| reduce |} : rdrop{nil; 'p} <--> nil
interactive_rw rdrop_cons {| reduce |} : rdrop{('k, 'w) :: 't; 'p} <--> ifthenelse{beq_int{'k; 'p}; rdrop{'t; 'p}; ('k, 'w) :: rdrop{'t; 'p}}

(* A store's part in the region [p, p+n) with its table entry at p, and the rest (LOCK-PLAN S5). *)
define unfold_skeep : skeep{'s; 'p; 'n} <--> (hkeep{st_h{'s}; 'p; 'n}, rkeep{st_r{'s}; 'p})
define unfold_sdrop : sdrop{'s; 'p; 'n} <--> (hfree{st_h{'s}; 'p; 'n}, rdrop{st_r{'s}; 'p})

(* The table after acquiring l: held column set to 1 at l (lockop_acquire's successor table). *)
define unfold_kacq : kacq{'k; 'l} <--> (fst{'k}, (lset{fst{snd{'k}}; 'l; 1}, snd{snd{'k}}))

(* The lock rules' assertions (F17).  lrat{p; n; c}: RegionAt(p, n, c) — the region table maps p to n and nothing else,
 * the heap holds exactly the cells of [p, p+n), with contents c.  islock: the entry is known and the store is empty.
 * acqpost: acquire's post, v. ⌜v = capv p⌝ ∗ islock ∗ ∃c. RegionAt(p, n, c) ∗ ⌜J i c⌝ (the value equation in BTerm{0}). *)
define unfold_lrat : lrat{'p; 'n; 'c} <--> lambda{s.
   ((rcont{st_h{'s}; 'p; 'n} = inl{'c} in list{int} + unit) &
    (all q: int. lget{st_r{'s}; 'q} = ifthenelse{beq_int{'q; 'p}; inl{'n}; inr{it}} in int + unit) &
    (all a: int. (lget{st_h{'s}; 'a} = inr{it} in int + unit or ('p <= 'a & 'a < 'p +@ 'n))))}
define unfold_islock : islock{'l; 'p; 'n; 'i} <--> lambda{g. lambda{s. (mem{('l, ('p, ('n, 'i))); 'g; KEnt} & (emp 's))}}
define unfold_acqpost : acqpost{'J; 'l; 'p; 'n; 'i} <--> lambda{v.
   starK{liftK{pure{('v = capv{'p} in BTerm{0})}}; starK{islock{'l; 'p; 'n; 'i}; liftK{aex{list{int}; c. star{lrat{'p; 'n; 'c}; pure{('J 'i 'c)}}}}}}}
(* Release (F17): the table after releasing l (held column 0 at l), and release's pre, islock * exists c. RegionAt(p, n, c) * J i c. *)
define unfold_krel : krel{'k; 'l} <--> (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}}))
define unfold_relpre : relpre{'J; 'l; 'p; 'n; 'i} <-->
   starK{islock{'l; 'p; 'n; 'i}; liftK{aex{list{int}; c. star{lrat{'p; 'n; 'c}; pure{('J 'i 'c)}}}}}
(* Newlock (F17): the pre RegionAt(p, n, c) * J i c (lifted), the table after newlock(capv p, j) (lockop_newlock's), and the post
 * v. exists l. v = lockv l * islock(l, p, n, i), written out. *)
define unfold_nlpre : nlpre{'J; 'p; 'n; 'i} <--> liftK{aex{list{int}; c. star{lrat{'p; 'n; 'c}; pure{('J 'i 'c)}}}}
define unfold_knew : knew{'k; 'p; 'j} <-->
   ((lfresh{fst{'k}}, 'p) :: fst{'k}, ((lfresh{fst{'k}}, 0) :: fst{snd{'k}}, (lfresh{fst{'k}}, vdec{'j}) :: snd{snd{'k}}))
define unfold_nlpost : nlpost{'p; 'n; 'i} <--> lambda{v. lambda{g. lambda{s.
   exst l: int. (('v = lockv{'l} in BTerm{0}) & mem{('l, ('p, ('n, 'i))); 'g; KEnt} & (emp 's))}}}

dform kent_df : KEnt = `"KEnt"
dform know_df : Know = `"Know"
dform assnk_df : AssnK = `"AssnK"
dform ksub_df : ksub{'g0; 'g} = `"ksub(" slot{'g0} `"; " slot{'g} `")"
dform ktie_df : ktie{'g; 'k; 'si} = `"ktie(" slot{'g} `"; " slot{'k} `"; " slot{'si} `")"
dform holdsK_df : holdsK{'P; 'g; 's} = `"holdsK(" slot{'P} `"; " slot{'g} `"; " slot{'s} `")"
dform safe4K_df : safe4K{'n; 'e; 's; 'g; 'J; 'Q} = `"safe4K{" slot{'n} `"; " slot{'e} `"; " slot{'s} `"; " slot{'g} `"}"
dform triple4K_df : triple4K{'J; 'P; 'e; 'Q} = `"{" slot{'P} `"} " slot{'e} `" {" slot{'Q} `"}K"

(* Well-formedness. *)
interactive kent_univ {| intro [] |} : sequent { <H> >- KEnt in univ[1:l] }
interactive kent_wf {| intro [] |} : sequent { <H> >- KEnt Type }
interactive know_univ {| intro [] |} : sequent { <H> >- Know in univ[1:l] }
interactive know_wf {| intro [] |} : sequent { <H> >- Know Type }
interactive assnk_univ {| intro [] |} : sequent { <H> >- AssnK in univ[2:l] }
interactive assnk_wf {| intro [] |} : sequent { <H> >- AssnK Type }

interactive ksub_univ {| intro [] |} :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g0; 'g} in univ[1:l] }

interactive ktie_univ {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- ktie{'g; 'k; 'si} in univ[1:l] }

interactive holdsK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{'P; 'g; 's} in univ[1:l] }

interactive safe4K_univ {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} in univ[1:l] }

interactive triple4K_univ {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} in univ[1:l] }

(* The step equations (the definition read one level). *)
interactive_rw safe4K_zero : safe4K{0; 'e; 's; 'g; 'J; 'Q} <--> "true"

interactive_rw safe4K_succ : ('n in nat) --> safe4K{'n +@ 1; 'e; 's; 'g; 'J; 'Q} <-->
   ((all u: "assert"{is_terminal{'e}}. decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void}) &
    (all sf: Store. all si: Store. all s0: Store. all k: Locks.
       (invs{'J; 'k; 'si} => all gw: Know. (ksub{'g; 'gw} => ktie{'gw; 'k; 'si} => st_union3{'s0; 's; 'si; 'sf} => store_ok{'s0} =>
          ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
           (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
              exst s1: Store. exst si1: Store. exst g1: Know.
                 (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                  st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q}))))))))

(* The same as types. *)
interactive ksub_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g0; 'g} Type }

interactive ktie_wf {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'si in Store } -->
   sequent { <H> >- ktie{'g; 'k; 'si} Type }

interactive holdsK_wf {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{'P; 'g; 's} Type }

interactive safe4K_wf {| intro [] |} :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} Type }

interactive starK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- starK{'P; 'R} in AssnK }

interactive liftK_univ {| intro [] |} :
   [wf] sequent { <H> >- 'P in Assn } -->
   sequent { <H> >- liftK{'P} in AssnK }

(* The knowledge order. *)
interactive ksub_refl {| intro [] |} :
   [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- ksub{'g; 'g} }

interactive ksub_trans 'g1 :
   [wf] sequent { <H> >- 'g0 in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'g2 in Know } -->
   sequent { <H> >- ksub{'g0; 'g1} } -->
   sequent { <H> >- ksub{'g1; 'g2} } -->
   sequent { <H> >- ksub{'g0; 'g2} }

(* Satisfaction is up-closed (every assertion is persistent in the knowledge). *)
interactive holdsK_mono 'g :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- ksub{'g; 'g1} } -->
   sequent { <H> >- holdsK{'P; 'g; 's} } -->
   sequent { <H> >- holdsK{'P; 'g1; 's} }

(* safe4K is monotone in the knowledge (no induction: one level read; a larger g quantifies over fewer worlds). *)
interactive safe4K_kmono_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all g: Know. all g1: Know.
      (ksub{'g; 'g1} => safe4K{'n; 'e; 's; 'g; 'J; 'Q} => safe4K{'n; 'e; 's; 'g1; 'J; 'Q}) }

interactive safe4K_kmono 'g :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- ksub{'g; 'g1} } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g; 'J; 'Q} } -->
   sequent { <H> >- safe4K{'n; 'e; 's; 'g1; 'J; 'Q} }

(* safe4K is down-closed in the step index. *)
interactive safe4K_mono_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- all n: nat. all m: nat. all e: BTerm{0}. all s: Store. all g: Know.
      ('m <= 'n => safe4K{'n; 'e; 's; 'g; 'J; 'Q} => safe4K{'m; 'e; 's; 'g; 'J; 'Q}) }

(* starK's introduction at one knowledge, from the two sides' stores. *)
interactive starK_intro 's1 's2 :
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's2 in Store } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- holdsK{'P; 'g; 's1} } -->
   sequent { <H> >- holdsK{'R; 'g; 's2} } -->
   sequent { <H> >- holdsK{starK{'P; 'R}; 'g; 's} }

(* The embedding reads L2's statement. *)
interactive holdsK_lift_intro :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{'P; 's} } -->
   sequent { <H> >- holdsK{liftK{'P}; 'g; 's} }

interactive holdsK_lift_elim 'g :
   [wf] sequent { <H> >- 'P in Assn } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{liftK{'P}; 'g; 's} } -->
   sequent { <H> >- holds{'P; 's} }

(* The terminal clause under a frame: Q at s gives Q * R at s (+) sR, at the same knowledge. *)
interactive term_frame_eK :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   [wf] sequent { <H> >- 'sR in Store } -->
   [wf] sequent { <H> >- 'sp in Store } -->
   [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- "assert"{is_terminal{'e}} } -->
   sequent { <H>; a: st_union{'sp; 's; 'sR}; b: holdsK{'R; 'g; 'sR}; d: decide{retv4{'e}; w. holdsK{'Q 'w; 'g; 's}; x. void} >-
      decide{retv4{'e}; w. holdsK{lambda{v. starK{'Q 'v; 'R}} 'w; 'g; 'sp}; x. void} }

(* THE FRAME RULE with knowledge, by induction on the step index: the frame rides in the environment's frame at every
   step, and R is carried to the successor's knowledge by up-closure (holdsK_mono). *)
interactive safe4K_frame_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all sR: Store. all sp: Store. all g: Know.
      (st_union{'sp; 's; 'sR} => holdsK{'R; 'g; 'sR} => safe4K{'n; 'e; 's; 'g; 'J; 'Q} =>
         safe4K{'n; 'e; 'sp; 'g; 'J; lambda{v. starK{'Q 'v; 'R}}}) }

interactive triple4K_frame :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{'P; 'R}; 'e; lambda{v. starK{'Q 'v; 'R}}} }

(* THE let RULE with knowledge (F15 let's statement on triple4K): the body premise is read at the bound term's final
   knowledge, which the let reaches unchanged (a let-at-ret step is the thread's, touches no lock, and keeps g). *)
interactive safe4K_let_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   sequent { <H> >- all v: BTerm{0}. all m: nat. all s1: Store. all g: Know. (holdsK{'R 'v; 'g; 's1} => safe4K{'m; 'e2['v]; 's1; 'g; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all s: Store. all g: Know.
      (safe4K{'n; 'e1; 's; 'g; 'J; 'R} => safe4K{'n; e_let{'ty; 'e1; x. 'e2['x]}; 's; 'g; 'J; 'Q}) }

interactive triple4K_let 'R :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e2['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e1; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple4K{'J; 'R 'v; 'e2['v]; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P; e_let{'ty; 'e1; x. 'e2['x]}; 'Q} }

(* The filters, pointwise (LOCK-PLAN S1, S3, S4; S2 is virl2_stok's lget_hfree). *)
interactive hkeep_wf {| intro [] |} :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- hkeep{'h; 'p; 'n} in Heap }
interactive rkeep_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } --> sequent { <H> >- rkeep{'l; 'p} in Heap }
interactive rdrop_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } --> sequent { <H> >- rdrop{'l; 'p} in Heap }

(* The two contradictions the filter inductions meet, closed once: a key inside the range is not a key outside it,
 * and a key equal to p is not a key unequal to p. *)
interactive beq_range_ne 'p 'n :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'u in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- band{le_bool{'p; 'u}; lt_bool{'u; 'p +@ 'n}} = btrue in bool } -->
   sequent { <H> >- band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}} = bfalse in bool } -->
   sequent { <H> >- beq_int{'u; 'a} = bfalse in bool }
interactive beq_range_ne2 'p 'n :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'u in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- band{le_bool{'p; 'u}; lt_bool{'u; 'p +@ 'n}} = bfalse in bool } -->
   sequent { <H> >- band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}} = btrue in bool } -->
   sequent { <H> >- beq_int{'u; 'a} = bfalse in bool }
interactive beq_key_ne 'p :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'u in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- beq_int{'u; 'p} = btrue in bool } -->
   sequent { <H> >- beq_int{'a; 'p} = bfalse in bool } -->
   sequent { <H> >- beq_int{'u; 'a} = bfalse in bool }

interactive beq_key_ne2 'p :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'u in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- beq_int{'u; 'p} = bfalse in bool } -->
   sequent { <H> >- beq_int{'a; 'p} = btrue in bool } -->
   sequent { <H> >- beq_int{'u; 'a} = bfalse in bool }

interactive lget_hkeep_aux :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all h: Heap. lget{hkeep{'h; 'p; 'n}; 'a} =
      ifthenelse{band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}}; lget{'h; 'a}; inr{it}} in int + unit }
interactive lget_rkeep_aux :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all l: Heap. lget{rkeep{'l; 'p}; 'a} = ifthenelse{beq_int{'a; 'p}; lget{'l; 'a}; inr{it}} in int + unit }
interactive lget_rdrop_aux :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all l: Heap. lget{rdrop{'l; 'p}; 'a} = ifthenelse{beq_int{'a; 'p}; inr{it}; lget{'l; 'a}} in int + unit }

(* S1, S3, S4 at one list, and S5: a store is the disjoint union of its region part and the rest. *)
interactive lget_hkeep :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{hkeep{'l; 'p; 'n}; 'a} =
      ifthenelse{band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}}; lget{'l; 'a}; inr{it}} in int + unit }
interactive lget_rkeep :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{rkeep{'l; 'p}; 'a} = ifthenelse{beq_int{'a; 'p}; lget{'l; 'a}; inr{it}} in int + unit }
interactive lget_rdrop :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{rdrop{'l; 'p}; 'a} = ifthenelse{beq_int{'a; 'p}; inr{it}; lget{'l; 'a}} in int + unit }

interactive skeep_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- skeep{'s; 'p; 'n} in Store }
interactive sdrop_wf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- sdrop{'s; 'p; 'n} in Store }

interactive ljoin_hsplit :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- ljoin{'h; hkeep{'h; 'p; 'n}; hfree{'h; 'p; 'n}} }
interactive ljoin_rsplit :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- ljoin{'l; rkeep{'l; 'p}; rdrop{'l; 'p}} }
interactive st_union_split :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- st_union{'s; skeep{'s; 'p; 'n}; sdrop{'s; 'p; 'n}} }

(* S6, acquire's split: a thread holding the empty store takes the region out of the pool (s0 = emp + si + sf becomes
 * s0 = skeep si + sdrop si + sf).  ljoin_emp_swap is the pointwise step: joining an empty side changes nothing. *)
interactive ljoin_emp_swap 'l1 'l2 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'l3 in Heap } --> [wf] sequent { <H> >- 'l4 in Heap } -->
   sequent { <H> >- all a: int. lget{'l1; 'a} = inr{it} in int + unit } -->
   sequent { <H> >- ljoin{'m; 'l1; 'l2} } -->
   sequent { <H> >- ljoin{'l2; 'l3; 'l4} } -->
   sequent { <H> >- ljoin{'m; 'l3; 'l4} }
interactive st_union3_acq 's :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- holds{emp; 's} } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } -->
   sequent { <H> >- st_union3{'s0; skeep{'si; 'p; 'n}; sdrop{'si; 'p; 'n}; 'sf} }

(* rcont, one cell at a time (R1), and it reads only the cells of [q, q+m) (R2). *)
interactive_rw rcont_zero {| reduce |} : rcont{'h; 'p; 0} <--> inl{nil}
interactive_rw rcont_succ : ('m in nat) --> rcont{'h; 'p; 'm +@ 1} <-->
   decide{rcont{'h; 'p; 'm}; l. decide{lget{'h; 'p +@ (('m +@ 1) -@ 1)}; v. inl{append{'l; 'v :: nil}}; x. inr{it}}; x. inr{it}}
interactive rcont_cong_aux :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'h2 in Heap } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- all m: nat. ((all a: int. ('q <= 'a => 'a < 'q +@ 'm => lget{'h; 'a} = lget{'h2; 'a} in int + unit)) =>
      rcont{'h; 'q; 'm} = rcont{'h2; 'q; 'm} in list{int} + unit) }

(* R3: a region read inside the kept part is the store's; a region disjoint from [p, p+n) reads the same after hfree. *)
interactive rcont_hkeep :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'm in nat } --> sequent { <H> >- 'm <= 'n } -->
   sequent { <H> >- rcont{hkeep{'h; 'p; 'n}; 'p; 'm} = rcont{'h; 'p; 'm} in list{int} + unit }
interactive rcont_hfree :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'm in nat } -->
   sequent { <H> >- 'q +@ 'm <= 'p or 'p +@ 'n <= 'q } -->
   sequent { <H> >- rcont{hfree{'h; 'p; 'n}; 'q; 'm} = rcont{'h; 'q; 'm} in list{int} + unit }

(* T1: a return at a value w is safe at every n once the post holds of w (no step, no fault). *)
interactive safe4K_ret 'w :
   [wf] sequent { <H> >- 'm in nat } --> [wf] sequent { <H> >- e_ret{'a} in BTerm{0} } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'w} } -->
   sequent { <H> >- holdsK{'Q 'w; 'g; 's} } -->
   sequent { <H> >- safe4K{'m; e_ret{'a}; 's; 'g; 'J; 'Q} }

(* I1's pieces.  A: two free locks with one base are one lock, so a second free lock's base is not p. *)
interactive base_ne 'k 'J 'si 'l 'l2 :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'p2 in int } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- lkfree{'k; 'l} } --> sequent { <H> >- lkfree{'k; 'l2} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{fst{'k}; 'l2} = inl{'p2} in int + unit } -->
   sequent { <H> >- "not"{'l = 'l2 in int} } -->
   sequent { <H> >- beq_int{'p2; 'p} = bfalse in bool }
(* B: two regions of a store_ok store at distinct bases do not overlap. *)
interactive region_disj 's0 :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'n2 in int } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- lget{st_r{'s0}; 'p2} = inl{'n2} in int + unit } -->
   sequent { <H> >- beq_int{'p2; 'p} = bfalse in bool } -->
   sequent { <H> >- 'p2 +@ 'n2 <= 'p or 'p +@ 'n <= 'p2 }
(* C: the pool's regions are regions of the whole store. *)
interactive pool_in_s0 's 'si 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'm in int } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_r{'si}; 'q} = inl{'m} in int + unit } -->
   sequent { <H> >- lget{st_r{'s0}; 'q} = inl{'m} in int + unit }
(* D, E: a lock free after the acquire of l is another lock, free before; and conversely. *)
interactive lkfree_kacq :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lkfree{kacq{'k; 'l}; 'l2} } -->
   sequent { <H> >- "not"{'l = 'l2 in int} & lkfree{'k; 'l2} }
interactive lkfree_kacq_intro :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- "not"{'l = 'l2 in int} } --> sequent { <H> >- lkfree{'k; 'l2} } -->
   sequent { <H> >- lkfree{kacq{'k; 'l}; 'l2} }

(* F: locks at different bases are different locks.  G: a region holding a outside [p, p+n) is not the region at p. *)
interactive lock_ne 'k 'p 'q :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{fst{'k}; 'l2} = inl{'q} in int + unit } -->
   sequent { <H> >- beq_int{'q; 'p} = bfalse in bool } -->
   sequent { <H> >- "not"{'l = 'l2 in int} }
interactive region_base_ne 'r 'n 'm 'a :
   [wf] sequent { <H> >- 'r in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'm in int } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{'r; 'p} = inl{'n} in int + unit } --> sequent { <H> >- lget{'r; 'q} = inl{'m} in int + unit } -->
   sequent { <H> >- 'q <= 'a } --> sequent { <H> >- 'a < 'q +@ 'm } -->
   sequent { <H> >- band{le_bool{'p; 'a}; lt_bool{'a; 'p +@ 'n}} = bfalse in bool } -->
   sequent { <H> >- beq_int{'q; 'p} = bfalse in bool }

(* The projections of the acquired table and of the split stores. *)
interactive kacq_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> sequent { <H> >- kacq{'k; 'l} in Locks }
interactive_rw fst_kacq {| reduce |} : fst{kacq{'k; 'l}} <--> fst{'k}
interactive_rw held_kacq {| reduce |} : fst{snd{kacq{'k; 'l}}} <--> lset{fst{snd{'k}}; 'l; 1}
interactive_rw idx_kacq {| reduce |} : snd{snd{kacq{'k; 'l}}} <--> snd{snd{'k}}
interactive_rw st_h_skeep {| reduce |} : st_h{skeep{'s; 'p; 'n}} <--> hkeep{st_h{'s}; 'p; 'n}
interactive_rw st_r_skeep {| reduce |} : st_r{skeep{'s; 'p; 'n}} <--> rkeep{st_r{'s}; 'p}
interactive_rw st_h_sdrop {| reduce |} : st_h{sdrop{'s; 'p; 'n}} <--> hfree{st_h{'s}; 'p; 'n}
interactive_rw st_r_sdrop {| reduce |} : st_r{sdrop{'s; 'p; 'n}} <--> rdrop{st_r{'s}; 'p}

(* I1: the pool after the acquire of a free lock l at base p (length n) is sdrop{si; p; n}, and invs holds of it. *)
interactive invs_acq 's0 :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- lkfree{'k; 'l} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{st_r{'si}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- all q: int. all m: int. (lget{st_r{'si}; 'q} = inl{'m} in int + unit => lget{st_r{'s0}; 'q} = inl{'m} in int + unit) } -->
   sequent { <H> >- invs{'J; kacq{'k; 'l}; sdrop{'si; 'p; 'n}} }

(* K1: the tie survives the acquire (the held cell of l becomes 1; every other entry is unchanged). *)
interactive held_kacq01 :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lkfree{'k; 'l} } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l2} = inl{0} in int + unit or lget{fst{snd{'k}}; 'l2} = inl{1} in int + unit } -->
   sequent { <H> >- lget{lset{fst{snd{'k}}; 'l; 1}; 'l2} = inl{0} in int + unit or lget{lset{fst{snd{'k}}; 'l; 1}; 'l2} = inl{1} in int + unit }
interactive ktie_acq 'J :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- ktie{'g; 'k; 'si} } --> sequent { <H> >- lkfree{'k; 'l} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } -->
   sequent { <H> >- ktie{'g; kacq{'k; 'l}; sdrop{'si; 'p; 'n}} }

(* The post's pieces. *)
interactive invj_univ {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- 'J 'i 'c in univ[1:l] }
interactive lrat_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- lrat{'p; 'n; 'c} in Assn }
interactive islock_wf {| intro [] |} :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- islock{'l; 'p; 'n; 'i} in AssnK }
interactive acqpost_wf {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- acqpost{'J; 'l; 'p; 'n; 'i} in BTerm{0} -> AssnK }
interactive st0_wf {| intro [] |} : sequent { <H> >- st0 in Store }
interactive emp_st0 : sequent { <H> >- holds{emp; st0} }
interactive st_union_st0_l :
   [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- st_union{'s; st0; 's} }
interactive st_union_st0_r :
   [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- st_union{'s; 's; st0} }
interactive lrat_skeep :
   [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- lget{st_r{'si}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- rcont{st_h{'si}; 'p; 'n} = inl{'c} in list{int} + unit } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; skeep{'si; 'p; 'n}} }

interactive holdsK_here :
   [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holds{'P 'g; 's} } -->
   sequent { <H> >- holdsK{'P; 'g; 's} }
(* P1: acquire's post holds of the region taken out of the pool, at any knowledge holding the entry. *)
interactive post_acq 'c :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} } -->
   sequent { <H> >- lget{st_r{'si}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- rcont{st_h{'si}; 'p; 'n} = inl{'c} in list{int} + unit } -->
   sequent { <H> >- 'J 'i 'c } -->
   sequent { <H> >- holdsK{acqpost{'J; 'l; 'p; 'n; 'i} capv{'p}; 'g; skeep{'si; 'p; 'n}} }

(* The rule's eliminations. *)
interactive inl_inj :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- inl{'a} = inl{'b} in int + unit } -->
   sequent { <H> >- 'a = 'b in int }
interactive lget_det 'h 'a 'b :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'x in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- 'a = 'b in int } -->
   sequent { <H> >- lget{'h; 'a} = inl{'x} in int + unit } --> sequent { <H> >- lget{'h; 'b} = inl{'y} in int + unit } -->
   sequent { <H> >- 'x = 'y in int }
interactive ksub_mem 'g :
   [wf] sequent { <H> >- 'x in KEnt } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'g1 in Know } -->
   sequent { <H> >- ksub{'g; 'g1} } --> sequent { <H> >- mem{'x; 'g; KEnt} } -->
   sequent { <H> >- mem{'x; 'g1; KEnt} }
interactive islock_e :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{islock{'l; 'p; 'n; 'i}; 'g; 's} } -->
   sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} & holds{emp; 's} }
interactive ktie_e 'g :
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- ktie{'g; 'k; 'si} } --> sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit & lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit &
      (lget{fst{snd{'k}}; 'l} = inl{0} in int + unit or lget{fst{snd{'k}}; 'l} = inl{1} in int + unit) &
      (lkfree{'k; 'l} => lget{st_r{'si}; 'p} = inl{'n} in int + unit) }
interactive inv_at 'k 'l :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- lkfree{'k; 'l} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{st_r{'si}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit } -->
   sequent { <H> >- exst c: list{int}. (rcont{st_h{'si}; 'p; 'n} = inl{'c} in list{int} + unit & ('J 'i 'c)) }
interactive pool_all 's 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } -->
   sequent { <H> >- all q: int. all m: int. (lget{st_r{'si}; 'q} = inl{'m} in int + unit => lget{st_r{'s0}; 'q} = inl{'m} in int + unit) }

(* F17's acquire rule. *)
interactive triple4K_acquire :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}} in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; islock{'l; 'p; 'n; 'i}; e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}};
      acqpost{'J; 'l; 'p; 'n; 'i}} }

(* ---- RELEASE (F17; DECLARATIONS 2026-11-09 06:48).  Union lookups: a side's cell is the union's; the union's is a side's. *)
interactive ljoin_l 'l1 'l2 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- ljoin{'m; 'l1; 'l2} } --> sequent { <H> >- lget{'l1; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'m; 'a} = inl{'v} in int + unit }
interactive ljoin_r 'l1 'l2 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- ljoin{'m; 'l1; 'l2} } --> sequent { <H> >- lget{'l2; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'m; 'a} = inl{'v} in int + unit }
interactive ljoin_disj 'm 'l1 'l2 'a 'v 'w :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- ljoin{'m; 'l1; 'l2} } --> sequent { <H> >- lget{'l1; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'l2; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- "false" }
interactive ljoin_cases 'm 'l1 'l2 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- ljoin{'m; 'l1; 'l2} } --> sequent { <H> >- lget{'m; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{'l1; 'a} = inl{'v} in int + unit or lget{'l2; 'a} = inl{'v} in int + unit }
interactive ljoin_emp_l 'l1 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- all a: int. lget{'l1; 'a} = inr{it} in int + unit } --> sequent { <H> >- ljoin{'m; 'l1; 'l2} } -->
   sequent { <H> >- lget{'m; 'b} = lget{'l2; 'b} in int + unit }
interactive ljoin_emp_r 'l2 :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'l1 in Heap } --> [wf] sequent { <H> >- 'l2 in Heap } -->
   [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- all a: int. lget{'l2; 'a} = inr{it} in int + unit } --> sequent { <H> >- ljoin{'m; 'l1; 'l2} } -->
   sequent { <H> >- lget{'m; 'b} = lget{'l1; 'b} in int + unit }

(* rcont is monotone in the heap: a region read in h reads the same in any heap extending h. *)
interactive rcont_sub_aux :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'h1 in Heap } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- all a: int. all v: int. (lget{'h; 'a} = inl{'v} in int + unit => lget{'h1; 'a} = inl{'v} in int + unit) } -->
   sequent { <H> >- all m: nat. all c: list{int}. (rcont{'h; 'q; 'm} = inl{'c} in list{int} + unit => rcont{'h1; 'q; 'm} = inl{'c} in list{int} + unit) }
interactive rcont_sub 'h :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'h1 in Heap } --> [wf] sequent { <H> >- 'q in int } -->
   [wf] sequent { <H> >- 'm in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- all a: int. all v: int. (lget{'h; 'a} = inl{'v} in int + unit => lget{'h1; 'a} = inl{'v} in int + unit) } -->
   sequent { <H> >- rcont{'h; 'q; 'm} = inl{'c} in list{int} + unit } -->
   sequent { <H> >- rcont{'h1; 'q; 'm} = inl{'c} in list{int} + unit }

(* lrat reads a store pointwise, so it holds of a union with an empty side. *)
interactive lrat_eq 's2 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's2 in Store } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- all a: int. lget{st_h{'s}; 'a} = lget{st_h{'s2}; 'a} in int + unit } -->
   sequent { <H> >- all q: int. lget{st_r{'s}; 'q} = lget{st_r{'s2}; 'q} in int + unit } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's2} } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} }
interactive lrat_union_l 's1 's2 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 's2 in Store } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } --> sequent { <H> >- holds{emp; 's1} } --> sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's2} } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} }
interactive lrat_union_r 's1 's2 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 's2 in Store } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } --> sequent { <H> >- holds{emp; 's2} } --> sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's1} } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} }

(* lrat's projections, and a free lock of k is never at the thread's base. *)
interactive lrat_base 'c :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit }
interactive lrat_rcont :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } -->
   sequent { <H> >- rcont{st_h{'s}; 'p; 'n} = inl{'c} in list{int} + unit }
interactive lrat_reg 's 'n 'c 'm :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'm in int } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- lget{st_r{'s}; 'q} = inl{'m} in int + unit } -->
   sequent { <H> >- 'q = 'p in int }
interactive lrat_cell 's 'c 'v :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- lget{st_h{'s}; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- 'p <= 'a & 'a < 'p +@ 'n }
interactive free_not_p 'J 'k 'si 's 'r 'p 'n 'l2 'q :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'r in Heap } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 'l2 in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- ljoin{'r; st_r{'s}; st_r{'si}} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- lkfree{'k; 'l2} } -->
   sequent { <H> >- lget{fst{'k}; 'l2} = inl{'q} in int + unit } --> sequent { <H> >- 'p = 'q in int } -->
   sequent { <H> >- "false" }

(* The pre, eliminated at s: the entry is known and s is exactly the region, with J i c. *)
interactive relpre_e :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{relpre{'J; 'l; 'p; 'n; 'i}; 'g; 's} } -->
   sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} & exst c: list{int}. (holds{lrat{'p; 'n; 'c}; 's} & ('J 'i 'c)) }
interactive relpre_wf {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- relpre{'J; 'l; 'p; 'n; 'i} in AssnK }

(* Held 0 is impossible: the thread holds region p, so the pool cannot, so the lock is not free. *)
interactive held_one 'g 'si 's 's0 'sf 'p 'n 'i :
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- ktie{'g; 'k; 'si} } --> sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit }

(* The released table. *)
interactive krel_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> sequent { <H> >- krel{'k; 'l} in Locks }
interactive_rw fst_krel {| reduce |} : fst{krel{'k; 'l}} <--> fst{'k}
interactive_rw held_krel {| reduce |} : fst{snd{krel{'k; 'l}}} <--> lset{fst{snd{'k}}; 'l; 0}
interactive_rw idx_krel {| reduce |} : snd{snd{krel{'k; 'l}}} <--> snd{snd{'k}}
interactive lkfree_krel :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lkfree{krel{'k; 'l}; 'l2} } -->
   sequent { <H> >- 'l = 'l2 in int or lkfree{'k; 'l2} }
interactive lkfree_krel_intro :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- 'l = 'l2 in int or lkfree{'k; 'l2} } -->
   sequent { <H> >- lkfree{krel{'k; 'l}; 'l2} }
interactive held_krel01 :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l2} = inl{0} in int + unit or lget{fst{snd{'k}}; 'l2} = inl{1} in int + unit } -->
   sequent { <H> >- lget{lset{fst{snd{'k}}; 'l; 0}; 'l2} = inl{0} in int + unit or lget{lset{fst{snd{'k}}; 'l; 0}; 'l2} = inl{1} in int + unit }

(* I2: after the release of l (held 1, base p, index i), the pool s1 = s (+) si with s exactly RegionAt(p, n, c), J i c. *)
interactive invs_rel 's 'si 'c 'p 'n 'i :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- st_union{'s1; 's; 'si} } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- 'J 'i 'c } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{snd{snd{'k}}; 'l} = inl{'i} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- invs{'J; krel{'k; 'l}; 's1} }

(* K for release: the tie survives (held 0 at l; a free entry at l reads its length from s, any other from si). *)
interactive ktie_rel 's 'si 'p 'n 'i :
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- ktie{'g; 'k; 'si} } --> sequent { <H> >- st_union{'s1; 's; 'si} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- ktie{'g; krel{'k; 'l}; 's1} }

(* The new split (the thread gives everything back) and the post at st0. *)
interactive st_union3_rel :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union{'s0; 's1; 'sf} } -->
   sequent { <H> >- st_union3{'s0; st0; 's1; 'sf} }
interactive islock_st0 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} } -->
   sequent { <H> >- holdsK{islock{'l; 'p; 'n; 'i}; 'g; st0} }

(* F17's release rule. *)
interactive triple4K_release :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- e_eff{'ty; release_op; args_cons{lockv{'l}; args_cons{capv{'p}; args_nil}}; x. e_ret{'x}} in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; relpre{'J; 'l; 'p; 'n; 'i}; e_eff{'ty; release_op; args_cons{lockv{'l}; args_cons{capv{'p}; args_nil}}; x. e_ret{'x}};
      lambda{v. islock{'l; 'p; 'n; 'i}}} }

(* ---- NEWLOCK (F17; DECLARATIONS 54bdb0c38).  lfresh is not a key. *)
interactive_rw lfresh_nil : lfresh{nil} <--> 0
interactive_rw lfresh_cons : lfresh{('k, 'w) :: 't} <--> max{'k +@ 1; lfresh{'t}}
interactive lfresh_gt_aux :
   sequent { <H> >- all b: Heap. all a: int. all v: int. (lget{'b; 'a} = inl{'v} in int + unit => 'a < lfresh{'b}) }
interactive lfresh_fresh :
   [wf] sequent { <H> >- 'b in Heap } --> sequent { <H> >- lget{'b; lfresh{'b}} = inr{it} in int + unit }
interactive lfresh_beq 'v :
   [wf] sequent { <H> >- 'b in Heap } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lget{'b; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- beq_int{lfresh{'b}; 'a} = bfalse in bool }
interactive fresh_ne 'b 'l 'q :
   [wf] sequent { <H> >- 'b in Heap } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- lget{'b; 'l} = inl{'q} in int + unit } --> sequent { <H> >- 'l = lfresh{'b} in int } -->
   sequent { <H> >- "false" }
interactive beq_refl :
   [wf] sequent { <H> >- 'a in int } --> sequent { <H> >- beq_int{'a; 'a} = btrue in bool }

(* The new table and its lookups. *)
interactive lget_cons_eq :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'w in int } --> [wf] sequent { <H> >- 't in Heap } -->
   sequent { <H> >- lget{('a, 'w) :: 't; 'a} = inl{'w} in int + unit }
interactive lget_cons_ne :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'w in int } --> [wf] sequent { <H> >- 't in Heap } -->
   [wf] sequent { <H> >- 'b in int } --> sequent { <H> >- beq_int{'a; 'b} = bfalse in bool } -->
   sequent { <H> >- lget{('a, 'w) :: 't; 'b} = lget{'t; 'b} in int + unit }
interactive knew_wf {| intro [] |} :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   sequent { <H> >- knew{'k; 'p; 'j} in Locks }
interactive_rw fst_knew {| reduce |} : fst{knew{'k; 'p; 'j}} <--> (lfresh{fst{'k}}, 'p) :: fst{'k}
interactive_rw held_knew {| reduce |} : fst{snd{knew{'k; 'p; 'j}}} <--> (lfresh{fst{'k}}, 0) :: fst{snd{'k}}
interactive_rw idx_knew {| reduce |} : snd{snd{knew{'k; 'p; 'j}}} <--> (lfresh{fst{'k}}, vdec{'j}) :: snd{snd{'k}}
interactive lkfree_knew 'p 'j :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- lkfree{knew{'k; 'p; 'j}; 'l2} } -->
   sequent { <H> >- lfresh{fst{'k}} = 'l2 in int or (beq_int{lfresh{fst{'k}}; 'l2} = bfalse in bool & lkfree{'k; 'l2}) }
interactive lkfree_knew_new :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   sequent { <H> >- lkfree{knew{'k; 'p; 'j}; lfresh{fst{'k}}} }
interactive lkfree_knew_old :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   [wf] sequent { <H> >- 'l2 in int } -->
   sequent { <H> >- beq_int{lfresh{fst{'k}}; 'l2} = bfalse in bool } --> sequent { <H> >- lkfree{'k; 'l2} } -->
   sequent { <H> >- lkfree{knew{'k; 'p; 'j}; 'l2} }
interactive kent_eq_e :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'c in int } -->
   [wf] sequent { <H> >- 'd in int } --> [wf] sequent { <H> >- 'a1 in int } --> [wf] sequent { <H> >- 'b1 in int } -->
   [wf] sequent { <H> >- 'c1 in int } --> [wf] sequent { <H> >- 'd1 in int } -->
   sequent { <H> >- ('a, ('b, ('c, 'd))) = ('a1, ('b1, ('c1, 'd1))) in KEnt } -->
   sequent { <H> >- 'a = 'a1 in int & 'b = 'b1 in int & 'c = 'c1 in int & 'd = 'd1 in int }
interactive know_cons_wf {| intro [] |} :
   [wf] sequent { <H> >- 'x in KEnt } --> [wf] sequent { <H> >- 'g in Know } --> sequent { <H> >- 'x :: 'g in Know }
interactive kent_mk_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'c in int } -->
   [wf] sequent { <H> >- 'd in int } --> sequent { <H> >- ('a, ('b, ('c, 'd))) in KEnt }
interactive ksub_cons :
   [wf] sequent { <H> >- 'x in KEnt } --> [wf] sequent { <H> >- 'g in Know } --> sequent { <H> >- ksub{'g; 'x :: 'g} }

(* The pre at s, and the region in s0. *)
interactive nlpre_e 'g :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{nlpre{'J; 'p; 'n; 'i}; 'g; 's} } -->
   sequent { <H> >- exst c: list{int}. (holds{lrat{'p; 'n; 'c}; 's} & ('J 'i 'c)) }
interactive nlpre_wf {| intro [] |} :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'i in int } --> sequent { <H> >- nlpre{'J; 'p; 'n; 'i} in AssnK }
interactive nlpost_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- nlpost{'p; 'n; 'i} in BTerm{0} -> AssnK }
interactive s0_has 's 'si 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit }

(* I3: the pool after newlock is s1 = s (+) si, the new lock free at p. *)
interactive invs_new 's 'si 'c 'n 'i :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } -->
   [wf] sequent { <H> >- 'j in BTerm{0} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- st_union{'s1; 's; 'si} } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- 'J 'i 'c } -->
   sequent { <H> >- vdec{'j} = 'i in int } -->
   sequent { <H> >- invs{'J; knew{'k; 'p; 'j}; 's1} }

(* K2: the tie, with the new entry in front of the world. *)
interactive ktie_new 's 'si :
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   sequent { <H> >- ktie{'g; 'k; 'si} } --> sequent { <H> >- st_union{'s1; 's; 'si} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- vdec{'j} = 'i in int } -->
   sequent { <H> >- ktie{(lfresh{fst{'k}}, ('p, ('n, 'i))) :: 'g; knew{'k; 'p; 'j}; 's1} }

interactive post_new :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } -->
   sequent { <H> >- holdsK{nlpost{'p; 'n; 'i} lockv{'l}; ('l, ('p, ('n, 'i))) :: 'g; st0} }

(* F17's newlock rule. *)
interactive triple4K_newlock :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } -->
   sequent { <H> >- aeval4{'j} ~ inl{'j} } --> sequent { <H> >- vdec{'j} = 'i in int } -->
   [wf] sequent { <H> >- e_eff{'ty; newlock_op; args_cons{capv{'p}; args_cons{'j; args_nil}}; x. e_ret{'x}} in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; nlpre{'J; 'p; 'n; 'i}; e_eff{'ty; newlock_op; args_cons{capv{'p}; args_cons{'j; args_nil}}; x. e_ret{'x}};
      nlpost{'p; 'n; 'i}} }

(* ---- ADEQUACY from NO knowledge (F17 condition 4): adeq4K is F14's adeq4 for triple4K at g = nil. *)
interactive ktie_nil :
   [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'si in Store } --> sequent { <H> >- ktie{nil; 'k; 'si} }
(* adeq4K_aux's witness types (postK*_wf without the ksub conjunct). *)
interactive postA3_wf :
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- fst{'c} in BTerm{0} } --> [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 'si1 in Store } --> [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q}) Type }
interactive postA2_wf :
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- fst{'c} in BTerm{0} } --> [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst g1: Know. (invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }
interactive postA1_wf :
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- fst{'c} in BTerm{0} } --> [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst si1: Store. exst g1: Know. (invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }
interactive adeq4K_aux 's 'si :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } --> [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all m: nat. safe4K{'m; 'e; 's; nil; 'J; 'Q} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- all n: nat. all c: Cfg4. (mem{'c; l4reach{'n; ('e, ('s0, 'k))}; Cfg4} =>
      (store_ok{fst{snd{'c}}} & (all m: nat. exst s1: Store. exst si1: Store. exst g1: Know.
         (invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'m; fst{'c}; 's1; 'g1; 'J; 'Q})))) }
interactive adeq4K 'P 's 'si :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} } --> sequent { <H> >- holdsK{'P; nil; 's} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- store_ok{'s0} } -->
   sequent { <H> >- all c: Cfg4. (reach4{('e, ('s0, 'k)); 'c} =>
      ("not"{fault4{'c} = btrue in bool} &
       (all u: "assert"{is_terminal{fst{'c}}}. exst s1: Store. exst si1: Store. exst g1: Know.
          (invs{'J; snd{snd{'c}}; 'si1} & st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} &
           decide{retv4{fst{'c}}; w. holdsK{'Q 'w; 'g1; 's1}; x. void})))) }

(* The successor post of safe4K_succ, at each of its three binders, as a type (a witness's wf goal, closed by one lemma). *)
interactive postK3_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 'g1 in Know } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q}) Type }

interactive postK2_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'si1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst g1: Know. (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }

interactive postK1_wf :
   [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- fst{'c} in BTerm{0} } -->
   [wf] sequent { <H> >- snd{'c} in Store * Locks } -->
   [wf] sequent { <H> >- 'gw in Know } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 's1 in Store } -->
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- (exst si1: Store. exst g1: Know. (ksub{'gw; 'g1} & invs{'J; snd{snd{'c}}; 'si1} & ktie{'g1; snd{snd{'c}}; 'si1} &
                     st_union3{fst{snd{'c}}; 's1; 'si1; 'sf} & safe4K{'n; fst{'c}; 's1; 'g1; 'J; 'Q})) Type }

(* The par's safety from its sides' and its body's, by induction on the step index; both sides at the SAME knowledge
   (F17), a side's step extending it and the other side carried along by safe4K_kmono. *)
interactive safe4K_par_aux :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   sequent { <H> >- all v1: BTerm{0}. all v2: BTerm{0}. all m: nat. all s: Store. all g: Know.
      (holdsK{starK{'Q1 'v1; 'Q2 'v2}; 'g; 's} => safe4K{'m; 'e['v1; 'v2]; 's; 'g; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all e1: BTerm{0}. all e2: BTerm{0}. all s1: Store. all s2: Store. all s: Store. all g: Know.
      (st_union{'s; 's1; 's2} => safe4K{'n; 'e1; 's1; 'g; 'J; 'Q1} => safe4K{'n; 'e2; 's2; 'g; 'J; 'Q2} =>
         safe4K{'n; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 's; 'g; 'J; 'Q}) }

(* THE par RULE with knowledge: {P1} e1 {Q1}K, {P2} e2 {Q2}K and, for every closed v1 v2, {Q1 v1 * Q2 v2} e[v1; v2] {Q}K
   give {P1 * P2} par {Q}K; the two sides share one knowledge, and no side condition names a region. *)
interactive triple4K_par 'Q1 'Q2 :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P1 in AssnK } -->
   [wf] sequent { <H> >- 'P2 in AssnK } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } -->
   [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H>; z1: BTerm{0}; z2: BTerm{0} >- e_par{'t1; 't2; 'z1; 'z2; x1, x2. 'e['x1; 'x2]} in BTerm{0} } -->
   [wf] sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- 'e['v1; 'v2] in BTerm{0} } -->
   [wf] sequent { <H> >- bind{x1. bind{x2. 'e['x1; 'x2]}} in BTerm } -->
   sequent { <H> >- bdepth{bind{x1. bind{x2. 'e['x1; 'x2]}}} = 2 in nat } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q1 in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P1; 'e1; 'Q1} } -->
   sequent { <H> >- triple4K{'J; 'P2; 'e2; 'Q2} } -->
   sequent { <H>; v1: BTerm{0}; v2: BTerm{0} >- triple4K{'J; starK{'Q1 'v1; 'Q2 'v2}; 'e['v1; 'v2]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{'P1; 'P2}; e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}; 'Q} }

(* ---- Q8 (F8; DECLARATIONS 33b33f7e6).  EFFBIND: an op's triple at x. e_ret{x} and the continuation's triple give the op with
   its continuation.  The one step of e_eff{...; x. e[x]} is the step of e_eff{...; x. e_ret{x}} with e[r] for e_ret{r}; the post
   at r is read off the ret's terminal clause, which needs the op's result to be a value (aeval4 r = inl r), a side premise per op. *)
interactive eff_fault_bind :
   [wf] sequent { <H> >- 'o in Operator } -->
   sequent { <H> >- fault4{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 'sk)} ~ fault4{(e_eff{'ty; 'o; 'al; x. e_ret{'x}}, 'sk)} }
interactive cfg_fst_wf :
   [wf] sequent { <H> >- 'c in Cfg4 } --> sequent { <H> >- fst{'c} in BTerm{0} }
interactive cfg_snd_wf :
   [wf] sequent { <H> >- 'c in Cfg4 } --> sequent { <H> >- snd{'c} in Store * Locks }
interactive ret0_wf :
   [wf] sequent { <H> >- 'r in BTerm{0} } --> sequent { <H> >- e_ret{'r} in BTerm{0} }
(* Intro forms of opt_e / dec_e (virl4_tri), for a goal that is a successor membership. *)
interactive opt_i :
   [wf] sequent { <H> >- 'T Type } --> [wf] sequent { <H> >- 'x in 'T } --> [wf] sequent { <H> >- 'y in 'T + unit } -->
   sequent { <H> >- 'y = inl{'x} in 'T + unit } -->
   sequent { <H> >- mem{'x; opt2l{'y}; 'T} }
interactive dec_i 'A 'a0 :
   [wf] sequent { <H> >- 'A Type } --> [wf] sequent { <H> >- 'y in 'A + unit } -->
   [wf] sequent { <H>; a: 'A >- 'F['a] in Cfg4 + unit } --> [wf] sequent { <H> >- 'a0 in 'A } -->
   sequent { <H> >- 'y = inl{'a0} in 'A + unit } --> sequent { <H> >- 'F['a0] = inl{'R} in Cfg4 + unit } -->
   sequent { <H> >- decide{'y; a. 'F['a]; b. inr{it}} = inl{'R} in Cfg4 + unit }
interactive inl_injT 'T :
   [wf] sequent { <H> >- 'T Type } --> [wf] sequent { <H> >- 'a in 'T } --> [wf] sequent { <H> >- 'b in 'T } -->
   sequent { <H> >- inl{'a} = inl{'b} in 'T + unit } -->
   sequent { <H> >- 'a = 'b in 'T }
interactive eff_succ_bind :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e['v] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; 'o; 'al; x. e_ret{'x}} in BTerm{0} } -->
   sequent { <H>; vs: list{BTerm{0}}; sk1: Store * Locks; rs: BTerm{0} * (Store * Locks);
      argev4{'al} = inl{'vs} in list{BTerm{0}} + unit; effstep4{'o; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit } -->
   sequent { <H> >- mem{'c; l4succ{(e_eff{'ty; 'o; 'al; x. 'e['x]}, 'sk)}; Cfg4} } -->
   sequent { <H> >- exst r: BTerm{0}. (aeval4{'r} = inl{'r} in BTerm{0} + unit &
      mem{(e_ret{'r}, snd{'c}); l4succ{(e_eff{'ty; 'o; 'al; x. e_ret{'x}}, 'sk)}; Cfg4} & fst{'c} = 'e['r] in BTerm{0}) }
interactive safe4K_ret_post 'm 'J :
   [wf] sequent { <H> >- 'm in nat } --> [wf] sequent { <H> >- 'r in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'r} = inl{'r} in BTerm{0} + unit } -->
   sequent { <H> >- safe4K{'m +@ 1; e_ret{'r}; 's; 'g; 'J; 'R} } -->
   sequent { <H> >- holdsK{'R 'r; 'g; 's} }
(* The continuation's safety at every index from the ret's: at 0 trivially, at m+1 the post at r holds (safe4K_ret_post). *)
interactive safe4K_retbind 'R 'r :
   [wf] sequent { <H> >- 'm in nat } --> [wf] sequent { <H> >- 'r in BTerm{0} } --> [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'r} = inl{'r} in BTerm{0} + unit } -->
   sequent { <H> >- safe4K{'m; e_ret{'r}; 's; 'g; 'J; 'R} } -->
   sequent { <H> >- all m1: nat. (holdsK{'R 'r; 'g; 's} => safe4K{'m1; 'e2; 's; 'g; 'J; 'Q}) } -->
   sequent { <H> >- safe4K{'m; 'e2; 's; 'g; 'J; 'Q} }
interactive safe4K_effbind :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; 'o; 'al; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   sequent { <H>; vs: list{BTerm{0}}; sk1: Store * Locks; rs: BTerm{0} * (Store * Locks);
      argev4{'al} = inl{'vs} in list{BTerm{0}} + unit; effstep4{'o; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit } -->
   sequent { <H> >- all v: BTerm{0}. all m: nat. all s1: Store. all g1: Know. (holdsK{'R 'v; 'g1; 's1} => safe4K{'m; 'e['v]; 's1; 'g1; 'J; 'Q}) } -->
   sequent { <H> >- all n: nat. all s: Store. all g: Know.
      (safe4K{'n; e_eff{'ty; 'o; 'al; x. e_ret{'x}}; 's; 'g; 'J; 'R} => safe4K{'n; e_eff{'ty; 'o; 'al; x. 'e['x]}; 's; 'g; 'J; 'Q}) }
interactive triple4K_effbind 'R :
   [wf] sequent { <H> >- 'J in InvT } -->
   [wf] sequent { <H> >- 'P in AssnK } -->
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; 'o; 'al; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H>; v: BTerm{0} >- 'e['v] in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- 'R in BTerm{0} -> AssnK } -->
   sequent { <H>; vs: list{BTerm{0}}; sk1: Store * Locks; rs: BTerm{0} * (Store * Locks);
      argev4{'al} = inl{'vs} in list{BTerm{0}} + unit; effstep4{'o; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit } -->
   sequent { <H> >- triple4K{'J; 'P; e_eff{'ty; 'o; 'al; x. e_ret{'x}}; 'R} } -->
   sequent { <H>; v: BTerm{0} >- triple4K{'J; 'R 'v; 'e['v]; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P; e_eff{'ty; 'o; 'al; x. 'e['x]}; 'Q} }

(* ACQUIRE_OWN (Q8, DECLARATIONS 33b33f7e6): acquire of a lock whose region the thread OWNS blocks.  The pre is release's: islock
   and the region at p.  The thread's store holds p, so held = 1 (held_one); acquire then has no step (lockop is inr), and it is
   not a fault (blocks4); so at every index there is no successor and no fault, and the triple holds for every post. *)
interactive triple4K_acquire_own :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; relpre{'J; 'l; 'p; 'n; 'i}; e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}}; 'Q} }

(* acquire's post, eliminated as release's pre is (relpre_e): the value equation's piece is empty, so the region is the store's. *)
interactive acqpost_e 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- holdsK{acqpost{'J; 'l; 'p; 'n; 'i} 'w; 'g; 's} } -->
   sequent { <H> >- mem{('l, ('p, ('n, 'i))); 'g; KEnt} & exst c: list{int}. (holds{lrat{'p; 'n; 'c}; 's} & ('J 'i 'c)) }
(* ACQUIRE_OWN from acquire's post: the second acquire of Q8 blocks. *)
interactive triple4K_acquire_own_ap 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; acqpost{'J; 'l; 'p; 'n; 'i} 'w; e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}}; 'Q} }

(* Precondition strengthening, and a value substitution out of the precondition (v = t[l] for some l, the triple read at t[l]). *)
interactive triple4K_pre 'P :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'P2 in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H>; g: Know; s: Store; holdsK{'P2; 'g; 's} >- holdsK{'P; 'g; 's} } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P2; 'e; 'Q} }
interactive triple4K_vsub 'v 'T bind{l. 'P2['l]} bind{l. 't['l]} bind{z. 'e['z]} :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'T Type } -->
   [wf] sequent { <H>; l: 'T >- 't['l] in BTerm{0} } --> [wf] sequent { <H>; l: 'T >- 'P2['l] in AssnK } -->
   [wf] sequent { <H>; z: BTerm{0} >- 'e['z] in BTerm{0} } --> [wf] sequent { <H> >- 'v in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H>; g: Know; s: Store; holdsK{'P; 'g; 's} >- exst l: 'T. ('v = 't['l] in BTerm{0} & holdsK{'P2['l]; 'g; 's}) } -->
   sequent { <H>; l: 'T >- triple4K{'J; 'P2['l]; 'e['t['l]]; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P; 'e['v]; 'Q} }

(* The effbind value premise for Q8's lock operations: a lock operation returns a value (lockv / capv). *)
interactive aeval_fst_tr :
   [wf] sequent { <H> >- 'X in Cfg4 } --> [wf] sequent { <H> >- 'rs in Cfg4 } -->
   sequent { <H> >- aeval4{fst{'X}} = inl{fst{'X}} in BTerm{0} + unit } -->
   sequent { <H> >- inl{'X} = inl{'rs} in Cfg4 + unit => aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }
interactive ite_aeval :
   [wf] sequent { <H> >- 'b in bool } --> [wf] sequent { <H> >- 'X in Cfg4 } --> [wf] sequent { <H> >- 'rs in Cfg4 } -->
   sequent { <H> >- aeval4{fst{'X}} = inl{fst{'X}} in BTerm{0} + unit } -->
   sequent { <H> >- ifthenelse{'b; inl{'X}; inr{it}} = inl{'rs} in Cfg4 + unit => aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }
interactive effval_newlock 'q 'j 'vs 'sk1 :
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'j in BTerm{0} } --> [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk1 in Store * Locks } --> [wf] sequent { <H> >- 'rs in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- aeval4{'j} ~ inl{'j} } -->
   sequent { <H> >- argev4{args_cons{capv{'q}; args_cons{'j; args_nil}}} = inl{'vs} in list{BTerm{0}} + unit } -->
   sequent { <H> >- effstep4{newlock_op; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit } -->
   sequent { <H> >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }
interactive effval_acquire 'l 'vs 'sk1 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk1 in Store * Locks } --> [wf] sequent { <H> >- 'rs in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- argev4{args_cons{lockv{'l}; args_nil}} = inl{'vs} in list{BTerm{0}} + unit } -->
   sequent { <H> >- effstep4{acquire_op; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit } -->
   sequent { <H> >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }

(* ---- ALLOC (Q8; DECLARATIONS route amended 2026-11-09 10:46): the region of n zero cells at p = rend of the WHOLE store goes to
   the thread.  Union algebra: the fresh block is prepended on the thread's side of every union on the path s0 = (t + sf), t = (s + si). *)
interactive zeros_lt 'n 'v :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lget{zeros{'p; 'n}; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- 'a < 'p +@ 'n }
interactive lget_app_emp :
   [wf] sequent { <H> >- 'Z in Heap } --> [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- all b: int. lget{'h; 'b} = inr{it} in int + unit } -->
   sequent { <H> >- lget{append{'Z; 'h}; 'a} = lget{'Z; 'a} in int + unit }
interactive fresh_sub 'm :
   [wf] sequent { <H> >- 'm in Heap } --> [wf] sequent { <H> >- 'x in Heap } --> [wf] sequent { <H> >- 'a in int } -->
   sequent { <H> >- lget{'m; 'a} = inr{it} in int + unit } -->
   sequent { <H> >- all v: int. (lget{'x; 'a} = inl{'v} in int + unit => lget{'m; 'a} = inl{'v} in int + unit) } -->
   sequent { <H> >- lget{'x; 'a} = inr{it} in int + unit }
interactive st_union_alloc :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 's2 in Store } -->
   [wf] sequent { <H> >- 'Z in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   sequent { <H> >- st_union{'s; 's1; 's2} } -->
   sequent { <H> >- all a: int. all v: int. (lget{'Z; 'a} = inl{'v} in int + unit => lget{st_h{'s2}; 'a} = inr{it} in int + unit) } -->
   sequent { <H> >- lget{st_r{'s2}; 'p} = inr{it} in int + unit } -->
   sequent { <H> >- st_union{(append{'Z; st_h{'s}}, ('p, 'n) :: st_r{'s}); (append{'Z; st_h{'s1}}, ('p, 'n) :: st_r{'s1}); 's2} }
interactive st_union3_alloc :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- store_ok{'s0} } --> sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } -->
   sequent { <H> >- st_union3{(append{zeros{rend{st_r{'s0}}; 'n}; st_h{'s0}}, (rend{st_r{'s0}}, 'n) :: st_r{'s0});
      (append{zeros{rend{st_r{'s0}}; 'n}; st_h{'s}}, (rend{st_r{'s0}}, 'n) :: st_r{'s}); 'si; 'sf} }
interactive lrat_alloc :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- holds{emp; 's} } -->
   sequent { <H> >- rcont{zeros{'p; 'n}; 'p; 'n} = inl{'c} in list{int} + unit } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; (append{zeros{'p; 'n}; st_h{'s}}, ('p, 'n) :: st_r{'s})} }
(* THE alloc RULE with knowledge, in bind form at an empty frame (Q8's alloc is first): the block of n zeros at p = rend of the
   whole store is the thread's, as lrat{p; n; c} with c its contents; the lock table and the pool are untouched. *)
interactive triple4K_alloc 'n 'c :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; alloc_op; args_cons{'a; args_nil}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'a} } -->
   sequent { <H> >- is_num{'a} ~ btrue } -->
   sequent { <H> >- vdec{'a} ~ 'n } -->
   sequent { <H> >- le_bool{'n; 0} ~ bfalse } -->
   sequent { <H>; q: int >- rcont{zeros{'q; 'n}; 'q; 'n} = inl{'c} in list{int} + unit } -->
   sequent { <H>; q: int >- triple4K{'J; liftK{lrat{'q; 'n; 'c}}; 'e[capv{'q}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; liftK{emp}; e_eff{'ty; alloc_op; args_cons{'a; args_nil}; x. 'e['x]}; 'Q} }

(* ---- Q8 (F8): {emp} l4t1 {_. False} on triple4K, for every J with J 0 [0], by the declared route (DECLARATIONS 33b33f7e6 and
   its 10:46 amendment): alloc ; effbind (newlock, pre) ; vsub (newlock's value) ; effbind (acquire) ; effbind (acquire_own). *)
interactive q8_false :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'e in BTerm{0} } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; liftK{lambda{s. "false"}}; 'e; 'Q} }

(* A binder over a closed term, which the normalizer leaves under the binders of a closed program. *)
interactive q8w_bt1 :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- bind{1; l. 't} in BTerm{1} }
interactive q8w_bt1b :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- bind{1; l. 't} in BTerm }
interactive q8w_d1 :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- 1 = bdepth{bind{1; l. 't}} in int }

(* Closed-term membership of Q8's concrete programs (the wf premises of effbind / acquire_own / vsub / alloc). *)
interactive q8w_lit0 :
   sequent { <H> >- lit0 in BTerm{0} }
interactive q8w_lit1 :
   sequent { <H> >- lit1 in BTerm{0} }
interactive q8w_nlc :
   [wf] sequent { <H> >- 'c in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}} in BTerm{0} }
interactive q8w_l4t1u :
   sequent { <H> >- e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; c.
      e_eff{ty_int; newlock_op; args_cons{'c; args_cons{lit0; args_nil}}; l.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}}} in BTerm{0} }
interactive q8w_al1 :
   [wf] sequent { <H> >- 'l in int } --> sequent { <H> >- args_cons{lockv{'l}; args_nil} in BTerm{0} }
interactive q8w_alv :
   [wf] sequent { <H> >- 'v in BTerm{0} } --> sequent { <H> >- args_cons{'v; args_nil} in BTerm{0} }
interactive q8w_alnl :
   [wf] sequent { <H> >- 'p in int } --> sequent { <H> >- args_cons{capv{'p}; args_cons{lit0; args_nil}} in BTerm{0} }
interactive q8w_alit1 :
   sequent { <H> >- args_cons{lit1; args_nil} in BTerm{0} }
interactive q8w_retlit0 :
   sequent { <H> >- e_ret{lit0} in BTerm{0} }
interactive q8w_acq_ret :
   [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}} in BTerm{0} }
interactive q8w_acq_lit :
   [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d2. e_ret{lit0}} in BTerm{0} }
interactive q8w_acq2 :
   [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d2. e_ret{lit0}}} in BTerm{0} }
interactive q8w_acqv_ret :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; acquire_op; args_cons{'v; args_nil}; x. e_ret{'x}} in BTerm{0} }
interactive q8w_acqv2 :
   [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- e_eff{ty_int; acquire_op; args_cons{'v; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'v; args_nil}; d2. e_ret{lit0}}} in BTerm{0} }
interactive q8w_nl_ret :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_eff{ty_int; newlock_op; args_cons{capv{'p}; args_cons{lit0; args_nil}}; x. e_ret{'x}} in BTerm{0} }
interactive q8w_s0 :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_eff{ty_int; newlock_op; args_cons{capv{'p}; args_cons{lit0; args_nil}}; l.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}} in BTerm{0} }
interactive q8w_al_ret :
   sequent { <H> >- e_eff{ty_int; alloc_op; args_cons{lit1; args_nil}; x. e_ret{'x}} in BTerm{0} }
interactive q8w_l4t1 :
   sequent { <H> >- l4t1 in BTerm{0} }

interactive q8_s3 'l 'p 'n 'i 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; acqpost{'J; 'l; 'p; 'n; 'i} 'w; e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d2. e_ret{lit0}};
      lambda{v. liftK{lambda{s. "false"}}}} }
interactive q8_s2 'l 'p 'n 'i :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- triple4K{'J; islock{'l; 'p; 'n; 'i}; e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{lockv{'l}; args_nil}; d2. e_ret{lit0}}}; lambda{v. liftK{lambda{s. "false"}}}} }
interactive q8_s1 'p 'v :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'v in BTerm{0} } -->
   sequent { <H> >- triple4K{'J; nlpost{'p; 1; 0} 'v; e_eff{ty_int; acquire_op; args_cons{'v; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'v; args_nil}; d2. e_ret{lit0}}}; lambda{v. liftK{lambda{s. "false"}}}} }
interactive q8w_rc1 :
   [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- rcont{zeros{'q; 1}; 'q; 1} = inl{0 :: nil} in list{int} + unit }
(* Q8's first precondition step: the allocated region, its contents [0] and J 0 [0] give newlock's pre (the pure part on st0). *)
interactive q8_pre0 :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- 'J 0 (0 :: nil) } -->
   sequent { <H>; g: Know; s: Store; holdsK{liftK{lrat{'p; 1; 0 :: nil}}; 'g; 's} >- holdsK{nlpre{'J; 'p; 1; 0}; 'g; 's} }
interactive q8_s0 'p :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- 'J 0 (0 :: nil) } -->
   sequent { <H> >- triple4K{'J; liftK{lrat{'p; 1; 0 :: nil}}; e_eff{ty_int; newlock_op; args_cons{capv{'p}; args_cons{lit0; args_nil}}; l.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d.
      e_eff{ty_int; acquire_op; args_cons{'l; args_nil}; d2. e_ret{lit0}}}}; lambda{v. liftK{lambda{s. "false"}}}} }
interactive q8_deadlock :
   [wf] sequent { <H> >- 'J in InvT } -->
   sequent { <H> >- 'J 0 (0 :: nil) } -->
   sequent { <H> >- triple4K{'J; liftK{emp}; l4t1; lambda{v. liftK{lambda{s. "false"}}}} }

(* ---- N1-S / N4-S (route 5c8ec264c): one deterministic local step.  A non-terminal e whose every tied world gives no fault and
   only successors (e2, s02, k) with s02 = s2 ⊎ si ⊎ sf (the table and the pool unchanged) is safe at n+1 when e2 is safe at n
   from s2.  The op rules over lrat are instances. *)
interactive safe4K_det 'e2 's2 :
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'e in BTerm{0} } --> [wf] sequent { <H> >- 'e2 in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's2 in Store } --> [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- "assert"{is_terminal{'e}} => "false" } -->
   sequent { <H>; sf: Store; si: Store; s0: Store; k: Locks; invs{'J; 'k; 'si}; gw: Know; ksub{'g; 'gw}; ktie{'gw; 'k; 'si};
      st_union3{'s0; 's; 'si; 'sf}; store_ok{'s0} >-
      ("not"{fault4{('e, ('s0, 'k))} = btrue in bool} &
       (all c: Cfg4. (mem{'c; l4succ{('e, ('s0, 'k))}; Cfg4} =>
          (fst{'c} = 'e2 in BTerm{0} & snd{snd{'c}} = 'k in Locks & st_union3{fst{snd{'c}}; 's2; 'si; 'sf})))) } -->
   sequent { <H> >- safe4K{'n; 'e2; 's2; 'g; 'J; 'Q} } -->
   sequent { <H> >- safe4K{'n +@ 1; 'e; 's; 'g; 'J; 'Q} }

(* load at the whole store s0: the region p live with length n, 0 <= i < n, the cell p+i holding v; the index an atom a (a value
   numeral with vdec a = i, as alloc's). *)
interactive step4_load 'n 'v 'i 'av :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- lget{st_h{'s0}; 'p +@ 'i} = inl{'v} in int + unit } -->
   sequent { <H> >- l4succ{(e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]}, ('s0, 'k))} =
      ('e[venc{'v}], ('s0, 'k)) :: nil in list{Cfg4} }
interactive fault4_load 'n 'v 'i 'av :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- lget{st_h{'s0}; 'p +@ 'i} = inl{'v} in int + unit } -->
   sequent { <H> >- fault4{(e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]}, ('s0, 'k))} = bfalse in bool }

(* A region's contents read cell by cell: rcont's list has length m and its i-th element is the cell q+i. *)
interactive rcont_nth_aux :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- all m: nat. all c: list{int}. (rcont{'h; 'q; 'm} = inl{'c} in list{int} + unit =>
      (length{'c} = 'm in int & all i: nat. ('i < 'm => lget{'h; 'q +@ 'i} = inl{nth{'c; 'i}} in int + unit))) }
interactive lrat_cellv 'n 'c :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'i} = inl{nth{'c; 'i}} in int + unit }
(* The thread's side of s0 = s ⊎ si ⊎ sf: its cells and its region table are s0's. *)
interactive thr_s0_h 's 'si 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_h{'s}; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{st_h{'s0}; 'a} = inl{'v} in int + unit }
interactive thr_s0_r 's 'si 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_r{'s}; 'a} = inl{'v} in int + unit } -->
   sequent { <H> >- lget{st_r{'s0}; 'a} = inl{'v} in int + unit }
interactive lrat_len 'p 's :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } -->
   sequent { <H> >- length{'c} = 'n in int }
interactive nthc_wf 'n :
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'i in nat } --> [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- length{'c} = 'n in int } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- nth{'c; 'i} in int }
(* LOAD over lrat (route 5c8ec264c): reading cell i of an owned region; the index an atom a (aeval4 a ~ inl a, a numeral of value i). *)
interactive triple4K_load 'n 'c 'i 'av :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- triple4K{'J; liftK{lrat{'p; 'n; 'c}}; 'e[venc{nth{'c; 'i}}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; liftK{lrat{'p; 'n; 'c}}; e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]}; 'Q} }

(* store at the whole store s0 (route 5c8ec264c): the region p live with length n, 0 <= i < n; the index and the value atoms a, b
   (value numerals, vdec a = i, vdec b = v); the cap is returned and the cell p+i set to v, the region table unchanged. *)
interactive step4_store 'n 'i 'v 'av 'bv :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- aeval4{'b} ~ inl{'bv} } --> sequent { <H> >- is_num{'bv} ~ btrue } --> sequent { <H> >- vdec{'bv} ~ 'v } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- l4succ{(e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]}, ('s0, 'k))} =
      ('e[capv{'p}], ((lset{st_h{'s0}; 'p +@ 'i; 'v}, st_r{'s0}), 'k)) :: nil in list{Cfg4} }
interactive fault4_store 'n 'i 'v 'av 'bv :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- aeval4{'b} ~ inl{'bv} } --> sequent { <H> >- is_num{'bv} ~ btrue } --> sequent { <H> >- vdec{'bv} ~ 'v } -->
   sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } --> sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- fault4{(e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]}, ('s0, 'k))} = bfalse in bool }
(* A store into the thread's cell a (present in s) updates s0 = s ⊎ si ⊎ sf on the same cell: s0' = s' ⊎ si ⊎ sf. *)
interactive st_union3_store 'w :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- st_union3{'s0; 's; 'si; 'sf} } --> sequent { <H> >- lget{st_h{'s}; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- st_union3{(lset{st_h{'s0}; 'a; 'v}, st_r{'s0}); (lset{st_h{'s}; 'a; 'v}, st_r{'s}); 'si; 'sf} }
(* A set at a reads the same everywhere else (L2's lget_lset at a <> b). *)
interactive lget_lset_ne :
   [wf] sequent { <H> >- 'l in Heap } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'v in int } --> sequent { <H> >- "not"{'a = 'b in int} } -->
   sequent { <H> >- lget{lset{'l; 'a; 'v}; 'b} = lget{'l; 'b} in int + unit }
(* A TOTAL list update (route note h129): lupd{c; j; v} sets element j of c to v and is the identity outside [0, length c),
   so lupd{c; j; v} in list{int} for every c and j (Itt_list2's replace_nth needs j in Index{c}, an obligation no generic
   substitution can meet). *)
define unfold_lupd : lupd{'c; 'j; 'v} <--> (list_ind{'c; lambda{k. nil}; h, t, r. lambda{k. (ifthenelse{beq_int{'k; 0}; 'v; 'h} :: ('r ('k -@ 1)))}} 'j)
interactive_rw lupd_nil {| reduce |} : lupd{nil; 'j; 'v} <--> nil
interactive_rw lupd_cons {| reduce |} : lupd{'u :: 't; 'j; 'v} <--> (ifthenelse{beq_int{'j; 0}; 'v; 'u} :: lupd{'t; 'j -@ 1; 'v})
interactive lupd_wf_aux :
   [wf] sequent { <H> >- 'v in int } --> sequent { <H> >- all l: list{int}. all j: int. (lupd{'l; 'j; 'v} in list{int}) }
interactive lupd_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'j in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lupd{'c; 'j; 'v} in list{int} }
interactive lupd_neg :
   [wf] sequent { <H> >- 'v in int } --> sequent { <H> >- all l: list{int}. all j: int. ('j < 0 => (lupd{'l; 'j; 'v} ~ 'l)) }
interactive lupd_app_lt :
   [wf] sequent { <H> >- 'x in list{int} } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- all l: list{int}. all j: int. ('j < length{'l} => (lupd{append{'l; 'x}; 'j; 'v} ~ append{lupd{'l; 'j; 'v}; 'x})) }
interactive lupd_snoc_len :
   [wf] sequent { <H> >- 'w in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- all l: list{int}. all j: int. ('j = length{'l} in int => (lupd{append{'l; 'w :: nil}; 'j; 'v} ~ append{'l; 'v :: nil})) }
(* A store into cell q+j (0 <= j < m) of a region read as c reads as lupd{c; j; v}. *)
interactive rcont_upd_aux :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- all m: nat. all c: list{int}. (rcont{'h; 'q; 'm} = inl{'c} in list{int} + unit =>
      all j: nat. ('j < 'm => rcont{lset{'h; 'q +@ 'j; 'v}; 'q; 'm} = inl{lupd{'c; 'j; 'v}} in list{int} + unit)) }
(* lrat after a store into cell i of the region: contents lupd{c; i; v}, the table unchanged. *)
interactive lrat_upd :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'i in nat } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- holds{lrat{'p; 'n; 'c}; 's} } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- holds{lrat{'p; 'n; lupd{'c; 'i; 'v}}; (lset{st_h{'s}; 'p +@ 'i; 'v}, st_r{'s})} }
(* STORE over lrat (route 5c8ec264c, contents lupd per h129): writing cell i of an owned region; index and value atoms a, b
   (aeval4 ~ inl, value numerals of value i and v); the cap is returned. *)
interactive triple4K_store 'n 'c 'i 'v 'av 'bv :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- aeval4{'b} ~ inl{'bv} } --> sequent { <H> >- is_num{'bv} ~ btrue } --> sequent { <H> >- vdec{'bv} ~ 'v } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- triple4K{'J; liftK{lrat{'p; 'n; lupd{'c; 'i; 'v}}}; 'e[capv{'p}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; liftK{lrat{'p; 'n; 'c}}; e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]}; 'Q} }
(* RET (route 5c8ec264c): a return at a value is safe from its post at that value; strengthen with triple4K_pre. *)
interactive triple4K_ret 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- e_ret{'a} in BTerm{0} } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'w} } -->
   sequent { <H> >- triple4K{'J; 'Q 'w; e_ret{'a}; 'Q} }
(* IF (route 5c8ec264c): the condition an atom evaluating to a boolean value w; each branch from P under its case. *)
interactive triple4K_if 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'e1 in BTerm{0} } --> [wf] sequent { <H> >- 'e2 in BTerm{0} } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   [wf] sequent { <H> >- 'w in BTerm } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   [wf] sequent { <H> >- e_if{'a; 'e1; 'e2} in BTerm{0} } -->
   sequent { <H> >- aeval4{'a} ~ inl{'w} } -->
   sequent { <H> >- is_true{'w} = btrue in bool or (is_true{'w} = bfalse in bool & is_false{'w} = btrue in bool) } -->
   sequent { <H>; is_true{'w} = btrue in bool >- triple4K{'J; 'P; 'e1; 'Q} } -->
   sequent { <H>; is_true{'w} = bfalse in bool; is_false{'w} = btrue in bool >- triple4K{'J; 'P; 'e2; 'Q} } -->
   sequent { <H> >- triple4K{'J; 'P; e_if{'a; 'e1; 'e2}; 'Q} }
(* release's result is a value (a_unit), for safe4K_effbind (route 5c8ec264c). *)
interactive effval_release 'l 'q 'vs 'sk1 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 'sk1 in Store * Locks } --> [wf] sequent { <H> >- 'rs in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- argev4{args_cons{lockv{'l}; args_cons{capv{'q}; args_nil}}} = inl{'vs} in list{BTerm{0}} + unit } -->
   sequent { <H> >- effstep4{release_op; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit } -->
   sequent { <H> >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }
(* islock is duplicable (F5), for par's split: an empty store is its own union. *)
interactive ljoin_self_emp :
   [wf] sequent { <H> >- 'l in Heap } --> sequent { <H> >- all a: int. lget{'l; 'a} = inr{it} in int + unit } -->
   sequent { <H> >- ljoin{'l; 'l; 'l} }
interactive st_union_emp_self :
   [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holds{emp; 's} } --> sequent { <H> >- st_union{'s; 's; 's} }
interactive islock_dup :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{islock{'l; 'p; 'n; 'i}; 'g; 's} } -->
   sequent { <H> >- holdsK{starK{islock{'l; 'p; 'n; 'i}; islock{'l; 'p; 'n; 'i}}; 'g; 's} }
(* POST weakening (route 5c8ec264c's triple4K_post): safety at Q gives safety at Q2 when Q v entails Q2 v, by induction on the index. *)
interactive safe4K_post_aux :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } --> [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   sequent { <H>; v: BTerm{0}; g: Know; s: Store; holdsK{'Q 'v; 'g; 's} >- holdsK{'Q2 'v; 'g; 's} } -->
   sequent { <H> >- all n: nat. all e: BTerm{0}. all s: Store. all g: Know. (safe4K{'n; 'e; 's; 'g; 'J; 'Q} => safe4K{'n; 'e; 's; 'g; 'J; 'Q2}) }
interactive triple4K_post 'Q :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } --> [wf] sequent { <H> >- 'Q2 in BTerm{0} -> AssnK } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q} } -->
   sequent { <H> >- all v: BTerm{0}. all g: Know. all s: Store. (holdsK{'Q 'v; 'g; 's} => holdsK{'Q2 'v; 'g; 's}) } -->
   sequent { <H> >- triple4K{'J; 'P; 'e; 'Q2} }

(* ---- N1-S (DECLARATIONS 2026-11-09 19:53): aeval4 of an encoded int (L2's aeval2_vencn / aeval2_venc one level up), and
   INC's y + 1. *)
interactive_rw aeval4_vencn : ('n in nat) --> aeval4{vencn{'n}} <--> inl{vencn{'n}}
interactive_rw aeval4_venc : ('i in int) --> aeval4{venc{'i}} <--> inl{venc{'i}}
interactive_rw aeval4_add1 : ('y in int) -->
   aeval4{a_prim{add_op; args_cons{venc{'y}; args_cons{num_b1{num_z}; args_nil}}}} <--> inl{venc{'y +@ 1}}

(* ---- N1-S (1): load and store under a frame (DECLARATIONS 2026-11-09 19:53), DERIVED by effbind + frame + ret + vsub over
   triple4K_load / triple4K_store.  The effbind value premises: load returns venc of an int, store returns capv. *)
(* Argument lists in BTerm{0} (virl4_prog's l4_acons0_wf / l4_anil0_wf, which are outside this module's extends chain). *)
interactive acons4_wf {| intro [] |} :
   [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'r in BTerm{0} } --> sequent { <H> >- args_cons{'a; 'r} in BTerm{0} }
interactive anil4_wf {| intro [] |} : sequent { <H> >- args_nil in BTerm{0} }
(* A closed term under n vacuous binders (the normal form of N1's leaves under its binders): q8w_bt1 / q8w_bt1b / q8w_d1 at every depth. *)
interactive n1w_btn_aux :
   [wf] sequent { <H> >- 't in BTerm{0} } --> sequent { <H> >- all n: nat. bind{'n; l. 't} in BTerm{'n} }
interactive n1w_btn :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- bind{'n; l. 't} in BTerm{'n} }
interactive n1w_btnb :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- bind{'n; l. 't} in BTerm }
interactive n1w_dn :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'n in nat } --> sequent { <H> >- 'n = bdepth{bind{'n; l. 't}} in int }
interactive effval_load 'q 'a 'av 'vs 'sk1 :
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'av in BTerm{0} } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } --> [wf] sequent { <H> >- 'sk1 in Store * Locks } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } -->
   sequent { <H> >- argev4{args_cons{capv{'q}; args_cons{'a; args_nil}}} = inl{'vs} in list{BTerm{0}} + unit } -->
   sequent { <H> >- effstep4{load_op; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit } -->
   sequent { <H> >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }
interactive effval_store 'q 'a 'b 'av 'bv 'vs 'sk1 :
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'av in BTerm{0} } --> [wf] sequent { <H> >- 'bv in BTerm{0} } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } --> [wf] sequent { <H> >- 'sk1 in Store * Locks } -->
   [wf] sequent { <H> >- 'rs in BTerm{0} * (Store * Locks) } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } -->
   sequent { <H> >- aeval4{'b} ~ inl{'bv} } --> sequent { <H> >- is_num{'bv} ~ btrue } -->
   sequent { <H> >- argev4{args_cons{capv{'q}; args_cons{'a; args_cons{'b; args_nil}}}} = inl{'vs} in list{BTerm{0}} + unit } -->
   sequent { <H> >- effstep4{store_op; 'vs; 'sk1} = inl{'rs} in (BTerm{0} * (Store * Locks)) + unit } -->
   sequent { <H> >- aeval4{fst{'rs}} = inl{fst{'rs}} in BTerm{0} + unit }

(* lrat with the op's result value pinned: the effbind post of a framed load / store. *)
define unfold_lratv : lratv{'w; 't; 'p; 'n; 'c} <--> lambda{s. (('w = 't in BTerm{0}) & (lrat{'p; 'n; 'c} 's))}
interactive lratv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'w in BTerm{0} } --> [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- lratv{'w; 't; 'p; 'n; 'c} in Assn }
interactive lratv_intro :
   [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{liftK{lrat{'p; 'n; 'c}}; 'g; 's} } -->
   sequent { <H> >- holdsK{liftK{lratv{'t; 't; 'p; 'n; 'c}}; 'g; 's} }
interactive lratv_star_e :
   [wf] sequent { <H> >- 'w in BTerm{0} } --> [wf] sequent { <H> >- 't in BTerm{0} } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{starK{liftK{lratv{'w; 't; 'p; 'n; 'c}}; 'R}; 'g; 's} } -->
   sequent { <H> >- exst u: unit. ('w = 't in BTerm{0} & holdsK{starK{liftK{lrat{'p; 'n; 'c}}; 'R}; 'g; 's}) }

interactive triple4K_load_fr 'n 'c 'i 'av :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'ty in BTerm{0} } -->
   [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'av in BTerm{0} } --> [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- 'i < 'n } --> sequent { <H> >- length{'c} = 'n in int } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'R}; 'e[venc{nth{'c; 'i}}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'R}; e_eff{'ty; load_op; args_cons{capv{'p}; args_cons{'a; args_nil}}; x. 'e['x]}; 'Q} }
interactive triple4K_store_fr 'n 'c 'i 'v 'av 'bv :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'i in nat } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } --> [wf] sequent { <H> >- 'b in BTerm{0} } -->
   [wf] sequent { <H> >- 'av in BTerm{0} } --> [wf] sequent { <H> >- 'bv in BTerm{0} } --> [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'av} } --> sequent { <H> >- is_num{'av} ~ btrue } --> sequent { <H> >- vdec{'av} ~ 'i } -->
   sequent { <H> >- aeval4{'b} ~ inl{'bv} } --> sequent { <H> >- is_num{'bv} ~ btrue } --> sequent { <H> >- vdec{'bv} ~ 'v } -->
   sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; lupd{'c; 'i; 'v}}}; 'R}; 'e[capv{'p}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'R}; e_eff{'ty; store_op; args_cons{capv{'p}; args_cons{'a; args_cons{'b; args_nil}}}; x. 'e['x]}; 'Q} }

(* ---- N1-S proper (DECLARATIONS 2026-11-09 19:53 / 20:06).  n1prog is virl4_prog's l4_N1, copied byte for byte (l4/trik/
   n1prog-check.py compares the two definitions).  n1J is the row's inv(v) := v in Z at F13's index 0; n1Q its post v in Z. *)
define unfold_ty_lock4 : ty_lock4 <--> mk_term{lock_op; nil}
define unfold_n1prog : n1prog <--> e_eff{ty_cap; alloc_op; args_cons{num_b1{num_z}; args_nil}; c. e_eff{ty_cap; store_op; args_cons{'c; args_cons{num_z; args_cons{num_z; args_nil}}}; c1. e_eff{ty_lock4; newlock_op; args_cons{'c1; args_cons{num_z; args_nil}}; l. e_par{ty_unit; ty_unit; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; q1, q2. e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; c2. e_eff{ty_int; load_op; args_cons{'c2; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'c2; args_nil}}; u. e_ret{'x}}}}}}}}
define unfold_n1J : n1J <--> lambda{i. lambda{c. exst v: int. ('c = 'v :: nil in list{int})}}
define unfold_n1Q : n1Q <--> lambda{v. liftK{pure{exst n: int. ('v = venc{'n} in BTerm{0})}}}
interactive n1J_wf {| intro [] |} :
   sequent { <H> >- n1J in InvT }
interactive n1Q_wf {| intro [] |} :
   sequent { <H> >- n1Q in BTerm{0} -> AssnK }
interactive n1J_at :
   [wf] sequent { <H> >- 'x in int } -->
   sequent { <H> >- n1J 0 ('x :: nil) }
interactive st_union_emp2 's1 's2 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 's2 in Store } --> sequent { <H> >- st_union{'s; 's1; 's2} } --> sequent { <H> >- holds{emp; 's1} } --> sequent { <H> >- holds{emp; 's2} } -->
   sequent { <H> >- holds{emp; 's} }
interactive acqpost_v 'J 'l 'n 'i 'g 's 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'w in BTerm{0} } --> sequent { <H> >- holdsK{acqpost{'J; 'l; 'p; 'n; 'i} 'w; 'g; 's} } -->
   sequent { <H> >- 'w = capv{'p} in BTerm{0} }
interactive nlpre_intro 'c :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holdsK{liftK{lrat{'p; 'n; 'c}}; 'g; 's} } --> sequent { <H> >- 'J 'i 'c } -->
   sequent { <H> >- holdsK{nlpre{'J; 'p; 'n; 'i}; 'g; 's} }
interactive n1_acq 'w :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'w in BTerm{0} } --> sequent { <H> >- holdsK{acqpost{n1J; 'l; 'q; 1; 0} 'w; 'g; 's} } -->
   sequent { <H> >- exst y: int. ('w = capv{'q} in BTerm{0} & holdsK{starK{liftK{lrat{'q; 1; 'y :: nil}}; islock{'l; 'q; 1; 0}}; 'g; 's}) }
interactive n1_rel 'c :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holdsK{starK{liftK{lrat{'q; 1; 'c}}; islock{'l; 'q; 1; 0}}; 'g; 's} } --> sequent { <H> >- n1J 0 'c } -->
   sequent { <H> >- holdsK{relpre{n1J; 'l; 'q; 1; 0}; 'g; 's} }
interactive n1_undup :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holdsK{starK{islock{'l; 'q; 1; 0}; islock{'l; 'q; 1; 0}}; 'g; 's} } -->
   sequent { <H> >- holdsK{islock{'l; 'q; 1; 0}; 'g; 's} }
interactive n1_post 'l 'q 'y :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'y in int } --> [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holdsK{islock{'l; 'q; 1; 0}; 'g; 's} } -->
   sequent { <H> >- holdsK{n1Q venc{'y}; 'g; 's} }
interactive n1_i3 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- triple4K{n1J; starK{liftK{lrat{'q; 1; 'y :: nil}}; islock{'l; 'q; 1; 0}}; e_eff{ty_cap; store_op; args_cons{capv{'q}; args_cons{num_z; args_cons{a_prim{add_op; args_cons{venc{'y}; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}; lambda{v. islock{'l; 'q; 1; 0}}} }
interactive n1_i2 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- triple4K{n1J; starK{liftK{lrat{'q; 1; 'y :: nil}}; islock{'l; 'q; 1; 0}}; e_eff{ty_int; load_op; args_cons{capv{'q}; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{capv{'q}; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}; lambda{v. islock{'l; 'q; 1; 0}}} }
interactive n1_i1 'w :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- triple4K{n1J; acqpost{n1J; 'l; 'q; 1; 0} 'w; e_eff{ty_int; load_op; args_cons{'w; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}; lambda{v. islock{'l; 'q; 1; 0}}} }
interactive n1_inc :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- triple4K{n1J; islock{'l; 'q; 1; 0}; e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; lambda{v. islock{'l; 'q; 1; 0}}} }
interactive n1_m3 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- triple4K{n1J; starK{liftK{lrat{'q; 1; 'y :: nil}}; islock{'l; 'q; 1; 0}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{capv{'q}; args_nil}}; u. e_ret{venc{'y}}}; n1Q} }
interactive n1_m2 :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- triple4K{n1J; starK{liftK{lrat{'q; 1; 'y :: nil}}; islock{'l; 'q; 1; 0}}; e_eff{ty_int; load_op; args_cons{capv{'q}; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{capv{'q}; args_nil}}; u. e_ret{'x}}}; n1Q} }
interactive n1_m1 'w :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'w in BTerm{0} } -->
   sequent { <H> >- triple4K{n1J; acqpost{n1J; 'l; 'q; 1; 0} 'w; e_eff{ty_int; load_op; args_cons{'w; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'w; args_nil}}; u. e_ret{'x}}}; n1Q} }
interactive n1_mt :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- triple4K{n1J; islock{'l; 'q; 1; 0}; e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; c2. e_eff{ty_int; load_op; args_cons{'c2; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'c2; args_nil}}; u. e_ret{'x}}}}; n1Q} }
interactive n1_par :
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- triple4K{n1J; starK{islock{'l; 'q; 1; 0}; islock{'l; 'q; 1; 0}}; e_par{ty_unit; ty_unit; e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; q1, q2. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; c2. e_eff{ty_int; load_op; args_cons{'c2; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'c2; args_nil}}; u. e_ret{'x}}}}}; n1Q} }
interactive n1_nl :
   [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- triple4K{n1J; liftK{lrat{'q; 1; 0 :: nil}}; e_eff{ty_lock4; newlock_op; args_cons{capv{'q}; args_cons{num_z; args_nil}}; l. e_par{ty_unit; ty_unit; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; q1, q2. e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; c2. e_eff{ty_int; load_op; args_cons{'c2; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'c2; args_nil}}; u. e_ret{'x}}}}}}; n1Q} }
interactive n1_st :
   [wf] sequent { <H> >- 'q in int } -->
   sequent { <H> >- triple4K{n1J; liftK{lrat{'q; 1; 0 :: nil}}; e_eff{ty_cap; store_op; args_cons{capv{'q}; args_cons{num_z; args_cons{num_z; args_nil}}}; c1. e_eff{ty_lock4; newlock_op; args_cons{'c1; args_cons{num_z; args_nil}}; l. e_par{ty_unit; ty_unit; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_int; load_op; args_cons{'d; args_cons{num_z; args_nil}}; y. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{a_prim{add_op; args_cons{'y; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}; q1, q2. e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; c2. e_eff{ty_int; load_op; args_cons{'c2; args_cons{num_z; args_nil}}; x. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'c2; args_nil}}; u. e_ret{'x}}}}}}}; n1Q} }
interactive n1_s :
   sequent { <H> >- triple4K{n1J; liftK{emp}; n1prog; n1Q} }

(* ---- N4-S (DECLARATIONS-L4 2026-11-09 21:23, home 21:27, copies 22:2x): each side's triple.  L3's four definitions the row
   uses, copied with l3_X renamed n4_X (l4/trik/n4l3-check.py: EQUAL to virl3_eq / virl3_tri byte for byte after the renaming). *)
define unfold_n4_rd32 : n4_rd32{'f; 'o} <-->
   ('f (3 +@ 'o)) +@ ((256 *@ ('f (4 +@ 'o))) +@ ((65536 *@ ('f (5 +@ 'o))) +@ (16777216 *@ ('f (6 +@ 'o)))))
define unfold_n4_layf : n4_layf{'f} <-->
   ((all i: int. ((3 <= 'i) => ('i < 67) => ((0 <= 'f 'i) & ('f 'i < 256)))) & (n4_rd32{'f; 4} < 4) & (n4_rd32{'f; 8} < 4))
define unfold_n4_fset : n4_fset{'f; 'i; 'v} <--> lambda{j. ifthenelse{beq_int{'j; 'i}; 'v; 'f 'j}}
define unfold_n4_fpost : n4_fpost{'f} <-->
   ifthenelse{lt_bool{24; ('f 0) +@ 1};
      ifthenelse{beq_int{n4_rd32{'f; 0}; 1297303345};
         ifthenelse{beq_int{'f (67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8})); 1};
            ifthenelse{lt_bool{0; 'f (83 +@ n4_rd32{'f; 4})};
               n4_fset{n4_fset{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; ('f (83 +@ n4_rd32{'f; 4})) -@ 1}; 1; 0}; 2; 24};
               n4_fset{'f; 1; 2}};
            n4_fset{'f; 1; 2}};
         n4_fset{'f; 1; 2}};
      n4_fset{'f; 1; 1}}
(* ltabk{f; n; k} = [f k; ...; f (k + n - 1)]; ltab{f; n} the table from 0.  N4's world w as L3's contents function f. *)
define unfold_ltabk : ltabk{'f; 'n; 'k} <--> (ind{'n; lambda{k. nil}; m, r. lambda{k. ('f 'k :: ('r ('k +@ 1)))}} 'k)
define unfold_ltab : ltab{'f; 'n} <--> ltabk{'f; 'n; 0}
(* l4_F4 (virl4_prog) byte for byte: bind{w. bind{lb. ...}} (l4/trik/n4prog-check.py). *)
define unfold_n4F : n4F <--> bind{w. bind{lb. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_z; args_nil}}; n. e_if{a_prim{le_op; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_cons{'n; args_nil}}}; e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_z}}; args_nil}}; magic0. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}; magic1. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b1{num_z}}}; args_nil}}; magic2. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b1{num_z}}}; args_nil}}; magic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'magic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'magic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'magic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'magic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; magic. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{'w; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{'lb; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'magic; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}}}}}}}}}}}; e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_b1{num_z}; args_nil}}}; w_x2. e_ret{'w_x2}}}}}}
(* The bucket lock's invariant at index 0: b holds 4 cells, each >= 0. *)
define unfold_n4J : n4J <--> lambda{i. lambda{c. exst v0: nat. exst v1: nat. exst v2: nat. exst v3: nat. ('c = 'v0 :: 'v1 :: 'v2 :: 'v3 :: nil in list{int})}}
interactive ltabk_wf_aux :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- all n: nat. all k: int. (ltabk{'f; 'n; 'k} in list{int}) }
interactive ltabk_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'k in int } -->
   sequent { <H> >- ltabk{'f; 'n; 'k} in list{int} }
interactive ltab_wf {| intro [] |} :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H> >- ltab{'f; 'n} in list{int} }
interactive ltabk_len :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- all n: nat. all k: int. (length{ltabk{'f; 'n; 'k}} = 'n in int) }
interactive ltabk_nth :
   [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- all n: nat. all k: int. all i: nat. ('i < 'n => nth{ltabk{'f; 'n; 'k}; 'i} = 'f ('k +@ 'i) in int) }
interactive ltabk_lupd_aux :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- all n: nat. all k: int. all a: int. (lupd{ltabk{'f; 'n; 'k}; 'a -@ 'k; 'v} = ltabk{n4_fset{'f; 'a; 'v}; 'n; 'k} in list{int}) }
interactive ltab_lupd :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lupd{ltab{'f; 'n}; 'i; 'v} = ltab{n4_fset{'f; 'i; 'v}; 'n} in list{int} }
interactive n4J_wf {| intro [] |} : sequent { <H> >- n4J in InvT }
(* N4-S (2): the bucket lock's invariant, and table extensionality. *)
interactive n4J_len 'i :
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- n4J 'i 'c } -->
   sequent { <H> >- length{'c} = 4 in int }
interactive n4J_nth 'i :
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 's in nat } -->
   sequent { <H> >- n4J 'i 'c } --> sequent { <H> >- 's < 4 } -->
   sequent { <H> >- nth{'c; 's} in nat }
interactive n4J_upd :
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in nat } -->
   sequent { <H> >- n4J 'i 'c } -->
   sequent { <H> >- n4J 'i lupd{'c; 'j; 'v} }
interactive fset_ne :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'j in int } -->
   [wf] sequent { <H> >- 'v in int } --> sequent { <H> >- "not"{'i = 'j in int} } -->
   sequent { <H> >- n4_fset{'f; 'j; 'v} 'i = 'f 'i in int }
interactive ltabk_ext_aux :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- all n: nat. all k: int. ((all i: int. ('k <= 'i => 'i < 'k +@ 'n => 'f 'i = 'g 'i in int)) =>
      ltabk{'f; 'n; 'k} = ltabk{'g; 'n; 'k} in list{int}) }
interactive ltab_ext :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'g in int -> int } --> [wf] sequent { <H> >- 'n in nat } -->
   sequent { <H>; i: int; 0 <= 'i; 'i < 'n >- 'f 'i = 'g 'i in int } -->
   sequent { <H> >- ltab{'f; 'n} = ltab{'g; 'n} in list{int} }
(* N4-S (3): a let-bound ret under a region frame (F4's three `let x <- ret(arith)`), DERIVED by let + ret + pre + vsub, the value
   carried in lratv as load_fr carries it. *)
interactive triple4K_letret 'n 'c 'w :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H> >- 'a in BTerm{0} } -->
   [wf] sequent { <H> >- 'w in BTerm{0} } --> [wf] sequent { <H> >- 'R in AssnK } -->
   [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H> >- aeval4{'a} ~ inl{'w} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'R}; 'e['w]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'R}; e_let{'ty; e_ret{'a}; x. 'e['x]}; 'Q} }

(* N4-S route (A) (DECLARATIONS-L4-METAPRL 2026-11-10 00:31): the program's membership is carried down the walk as one hypothesis. *)
(* virl4_prog's l4_hd_nth / l4_nth_tl / l4_bind_nth restated (virl4_prog is outside trik's chain): the normalizer's vector-bind projections. *)
interactive_rw n4_hd_nth : hd{'l} <--> nth{'l; 0}
interactive_rw n4_nth_tl : ('i in nat) --> nth{tl{'l}; 'i} <--> nth{'l; 'i +@ 1}
interactive_rw n4_bind_nth : ('n in nat) --> ('k in nat) --> ('k < 'n) -->
   bind{'n; l. nth{'l; 'k}} <--> var{'k; ('n -@ 'k) -@ 1}
interactive n4F_wf : sequent { <H> >- n4F in BTerm }
interactive n4F_dp : sequent { <H> >- bdepth{n4F} = 2 in int }
interactive n4P_wf :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- subst{subst{n4F; capv{'p}}; lockv{'l}} in BTerm{0} }
interactive eff_k0 'H :
   sequent { <H>; u: e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0}; <J['u]>; z: BTerm{0} >- 'e['z] in BTerm{0} }
interactive eff_r0 'H :
   sequent { <H>; u: e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0}; <J['u]> >- e_eff{'ty; 'o; 'al; x. e_ret{'x}} in BTerm{0} }
interactive let_k0 'H :
   sequent { <H>; u: e_let{'ty; 'e1; x. 'e2['x]} in BTerm{0}; <J['u]>; z: BTerm{0} >- 'e2['z] in BTerm{0} }
interactive let_z0 'H :
   sequent { <H>; u: e_let{'ty; 'e1; x. 'e2['x]} in BTerm{0}; <J['u]>; z: BTerm{0} >- e_let{'ty; 'z; x. 'e2['x]} in BTerm{0} }
interactive if_10 'H :
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]> >- 'e1 in BTerm{0} }
interactive if_20 'H :
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]> >- 'e2 in BTerm{0} }
(* Forward forms: the next program's membership enters the context as a hypothesis (the walk carries it). *)
interactive eff_kf 'H 't :
   [wf] sequent { <H>; u: e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0}; <J['u]> >- 't in BTerm{0} } -->
   sequent { <H>; u: e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0}; <J['u]>; v: 'e['t] in BTerm{0} >- 'C['u] } -->
   sequent { <H>; u: e_eff{'ty; 'o; 'al; x. 'e['x]} in BTerm{0}; <J['u]> >- 'C['u] }
interactive let_kf 'H 't :
   [wf] sequent { <H>; u: e_let{'ty; 'e1; x. 'e2['x]} in BTerm{0}; <J['u]> >- 't in BTerm{0} } -->
   sequent { <H>; u: e_let{'ty; 'e1; x. 'e2['x]} in BTerm{0}; <J['u]>; v: 'e2['t] in BTerm{0} >- 'C['u] } -->
   sequent { <H>; u: e_let{'ty; 'e1; x. 'e2['x]} in BTerm{0}; <J['u]> >- 'C['u] }
interactive if_1f 'H :
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]>; v: 'e1 in BTerm{0} >- 'C['u] } -->
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]> >- 'C['u] }
interactive if_2f 'H :
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]>; v: 'e2 in BTerm{0} >- 'C['u] } -->
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]> >- 'C['u] }
(* N4-S (4): the side's post, and the walk with L3's layout as a hypothesis (n4_side rearranges the declared pre into this). *)
define unfold_n4Post : n4Post{'f; 'p; 'l; 'pb} <--> lambda{v. starK{liftK{pure{('v = capv{'p} in BTerm{0})}}; starK{islock{'l; 'pb; 4; 0};
   liftK{aex{int; t. star{pure{(0 <= 't)}; lrat{'p; 83; ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83}}}}}}}}
interactive ltab_nth_wf :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- 'i < 'n } --> sequent { <H> >- nth{ltab{'f; 'n}; 'i} in int }
interactive n4Post_wf :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> sequent { <H> >- n4Post{'f; 'p; 'l; 'pb} in BTerm{0} -> AssnK }
(* The walk's first test, le(24, n) on a loaded value: interp's le is lt_bool{i; j + 1}. *)
interactive_rw aeval4_le24 : ('y in int) -->
   aeval4{a_prim{le_op; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_cons{venc{'y}; args_nil}}}} <--> inl{vbool{lt_bool{24; 'y +@ 1}}}
interactive if_a0 'H :
   sequent { <H>; u: e_if{'a; 'e1; 'e2} in BTerm{0}; <J['u]> >- 'a in BTerm{0} }
interactive_rw n4_istrue_vb : ('b in bool) --> is_true{vbool{'b}} <--> 'b
interactive vb_disj :
   [wf] sequent { <H> >- 'b in bool } -->
   sequent { <H> >- is_true{vbool{'b}} = btrue in bool or (is_true{vbool{'b}} = bfalse in bool & is_false{vbool{'b}} = btrue in bool) }
(* The leaves' contents (N4S-PLAN OWED 6).  K = 83 + rd32(f, 4), the bucket cell, is outside 0..82 under the layout. *)
interactive n4_rd4_nn :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 0 <= n4_rd32{'f; 4} }
interactive n4_leafF :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 't in int } --> sequent { <H> >- n4_layf{'f} } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = bfalse in bool } -->
   sequent { <H> >- lupd{ltab{'f; 83}; 1; 1} = ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83} in list{int} }
(* A leaf's post: the region holds L3's post contents for some t >= 0, and the lock is kept. *)
interactive n4post_intro 't :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 't in int } --> [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- 0 <= 't } --> sequent { <H> >- 'c = ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83} in list{int} } -->
   sequent { <H> >- all g: Know. all s: Store. (holdsK{starK{liftK{lrat{'p; 83; 'c}}; islock{'l; 'pb; 4; 0}}; 'g; 's} =>
      holdsK{n4Post{'f; 'p; 'l; 'pb} capv{'p}; 'g; 's}) }
interactive n4_ret 't :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 't in int } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- 0 <= 't } --> sequent { <H> >- 'c = ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83} in list{int} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 83; 'c}}; islock{'l; 'pb; 4; 0}}; e_ret{capv{'p}}; n4Post{'f; 'p; 'l; 'pb}} }
(* virl4_prog's atom wf intros (l4_*0_wf) restated: virl4_prog is outside trik's chain (trap 485). *)
interactive n4_addop0_wf {| intro [] |} : sequent { <H> >- mk_term{add_op; nil} in BTerm{0} }
interactive n4_subop0_wf {| intro [] |} : sequent { <H> >- mk_term{sub_op; nil} in BTerm{0} }
interactive n4_mulop0_wf {| intro [] |} : sequent { <H> >- mk_term{mul_op; nil} in BTerm{0} }
interactive n4_ltop0_wf {| intro [] |} : sequent { <H> >- mk_term{lt_op; nil} in BTerm{0} }
interactive n4_leop0_wf {| intro [] |} : sequent { <H> >- mk_term{le_op; nil} in BTerm{0} }
interactive n4_eqop0_wf {| intro [] |} : sequent { <H> >- mk_term{eq_op; nil} in BTerm{0} }
interactive n4_andop0_wf {| intro [] |} : sequent { <H> >- mk_term{and_op; nil} in BTerm{0} }
interactive n4_prim0_wf {| intro [] |} :
   [wf] sequent { <H> >- mk_term{'p; nil} in BTerm{0} } -->
   [wf] sequent { <H> >- 'al in BTerm{0} } -->
   sequent { <H> >- a_prim{'p; 'al} in BTerm{0} }
interactive n4_numz0_wf {| intro [] |} : sequent { <H> >- num_z in BTerm{0} }
interactive n4_num00_wf {| intro [] |} : [wf] sequent { <H> >- 'n in BTerm{0} } --> sequent { <H> >- num_b0{'n} in BTerm{0} }
interactive n4_num10_wf {| intro [] |} : [wf] sequent { <H> >- 'n in BTerm{0} } --> sequent { <H> >- num_b1{'n} in BTerm{0} }
(* F4's 32-bit little-endian word from four loaded bytes (the three `let x <- ret(arith)`). *)
interactive_rw aeval4_w32 : ('x0 in int) --> ('x1 in int) --> ('x2 in int) --> ('x3 in int) -->
   aeval4{a_prim{add_op; args_cons{venc{'x0}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{venc{'x1}; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{venc{'x2}; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{venc{'x3}; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}} <-->
   inl{venc{'x0 +@ ((256 *@ 'x1) +@ ((65536 *@ 'x2) +@ (16777216 *@ 'x3)))}}
interactive w32_wf :
   [wf] sequent { <H> >- 'x0 in int } --> [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'x3 in int } -->
   sequent { <H> >- a_prim{add_op; args_cons{venc{'x0}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{venc{'x1}; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{venc{'x2}; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{venc{'x3}; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}} in BTerm{0} }
interactive w32_ev :
   [wf] sequent { <H> >- 'x0 in int } --> [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'x3 in int } -->
   sequent { <H> >- aeval4{a_prim{add_op; args_cons{venc{'x0}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{venc{'x1}; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{venc{'x2}; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{venc{'x3}; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}} ~ inl{venc{'x0 +@ ((256 *@ 'x1) +@ ((65536 *@ 'x2) +@ (16777216 *@ 'x3)))}} }
interactive w32v_wf :
   [wf] sequent { <H> >- 'x0 in int } --> [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'x3 in int } -->
   sequent { <H> >- venc{'x0 +@ ((256 *@ 'x1) +@ ((65536 *@ 'x2) +@ (16777216 *@ 'x3)))} in BTerm{0} }
(* N4-S (4): the walk with L3's layout as a hypothesis (n4Post, ltab_nth_wf, n4Post_wf are in virl4_trik since head 132). *)
interactive w32i_wf :
   [wf] sequent { <H> >- 'x0 in int } --> [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'x3 in int } -->
   sequent { <H> >- 'x0 +@ ((256 *@ 'x1) +@ ((65536 *@ 'x2) +@ (16777216 *@ 'x3))) in int }
interactive ltab_nth :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'i in nat } -->
   sequent { <H> >- 'i < 'n } --> sequent { <H> >- nth{ltab{'f; 'n}; 'i} = 'f 'i in int }
interactive n4_rdq0 :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- nth{ltab{'f; 83}; 3} +@ ((256 *@ nth{ltab{'f; 83}; 4}) +@ ((65536 *@ nth{ltab{'f; 83}; 5}) +@ (16777216 *@ nth{ltab{'f; 83}; 6}))) = n4_rd32{'f; 0} in int }
interactive n4_rdq4 :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- nth{ltab{'f; 83}; 7} +@ ((256 *@ nth{ltab{'f; 83}; 8}) +@ ((65536 *@ nth{ltab{'f; 83}; 9}) +@ (16777216 *@ nth{ltab{'f; 83}; 10}))) = n4_rd32{'f; 4} in int }
interactive n4_rdq8 :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- nth{ltab{'f; 83}; 11} +@ ((256 *@ nth{ltab{'f; 83}; 12}) +@ ((65536 *@ nth{ltab{'f; 83}; 13}) +@ (16777216 *@ nth{ltab{'f; 83}; 14}))) = n4_rd32{'f; 8} in int }
(* n4_sC's pieces (N4S-PLAN head-132 late NEXT (1)). *)
interactive n4_rd8_nn :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 0 <= n4_rd32{'f; 8} }
interactive acl_ev :
   [wf] sequent { <H> >- 'xs in int } --> [wf] sequent { <H> >- 'xt in int } -->
   sequent { <H> >- aeval4{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{venc{'xt}; args_nil}}}; args_nil}}}} ~ inl{venc{67 +@ (('xs *@ 4) +@ 'xt)}} }
interactive acl_wf :
   [wf] sequent { <H> >- 'xs in int } --> [wf] sequent { <H> >- 'xt in int } --> sequent { <H> >- a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{venc{'xt}; args_nil}}}; args_nil}}} in BTerm{0} }
interactive acl_rng :
   [wf] sequent { <H> >- 'f in int -> int } --> sequent { <H> >- n4_layf{'f} } -->
   sequent { <H> >- 0 <= 67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8}) & 67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8}) < 83 }
interactive starK_comm_h :
   [wf] sequent { <H> >- 'P in AssnK } --> [wf] sequent { <H> >- 'R in AssnK } --> [wf] sequent { <H> >- 'g in Know } -->
   [wf] sequent { <H> >- 's in Store } --> sequent { <H> >- holdsK{starK{'P; 'R}; 'g; 's} } --> sequent { <H> >- holdsK{starK{'R; 'P}; 'g; 's} }
interactive triple4K_acq_fr :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'n2 in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H>; cb: list{int}; u: 'J 'i 'cb >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; starK{islock{'l; 'pb; 'n2; 'i}; liftK{lrat{'pb; 'n2; 'cb}}}}; 'e[capv{'pb}]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; islock{'l; 'pb; 'n2; 'i}}; e_eff{'ty; acquire_op; args_cons{lockv{'l}; args_nil}; x. 'e['x]}; 'Q} }
interactive starK_rot_h :
   [wf] sequent { <H> >- 'A in AssnK } --> [wf] sequent { <H> >- 'B in AssnK } --> [wf] sequent { <H> >- 'C in AssnK } -->
   [wf] sequent { <H> >- 'g in Know } --> [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- holdsK{starK{'A; starK{'B; 'C}}; 'g; 's} } --> sequent { <H> >- holdsK{starK{'C; starK{'A; 'B}}; 'g; 's} }
interactive triple4K_rel_fr :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in list{int} } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'n2 in nat } --> [wf] sequent { <H> >- 'i in int } -->
   [wf] sequent { <H> >- 'cb in list{int} } --> [wf] sequent { <H> >- 'ty in BTerm{0} } --> [wf] sequent { <H>; x: BTerm{0} >- 'e['x] in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; release_op; args_cons{lockv{'l}; args_cons{capv{'pb}; args_nil}}; x. 'e['x]} in BTerm{0} } -->
   [wf] sequent { <H> >- e_eff{'ty; release_op; args_cons{lockv{'l}; args_cons{capv{'pb}; args_nil}}; x. e_ret{'x}} in BTerm{0} } -->
   [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } --> sequent { <H> >- 'J 'i 'cb } -->
   sequent { <H>; v: BTerm{0} >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; islock{'l; 'pb; 'n2; 'i}}; 'e['v]; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{lrat{'pb; 'n2; 'cb}}; starK{liftK{lrat{'p; 'n; 'c}}; islock{'l; 'pb; 'n2; 'i}}}; e_eff{'ty; release_op; args_cons{lockv{'l}; args_cons{capv{'pb}; args_nil}}; x. 'e['x]}; 'Q} }
interactive_rw n4_isbool_vb : ('b in bool) --> is_bool{vbool{'b}} <--> btrue
interactive_rw bool2_vb : ('b1 in bool) --> ('b2 in bool) --> bool2{vbool{'b1}; vbool{'b2}; a, b. band{'a; 'b}} <--> inl{vbool{band{'b1; 'b2}}}
interactive tst_ev :
   [wf] sequent { <H> >- 'xm in int } --> [wf] sequent { <H> >- 'xa in int } --> [wf] sequent { <H> >- 'xb in int } -->
   sequent { <H> >- aeval4{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xa}; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{venc{'xb}; args_nil}}}; args_nil}}}; args_nil}}}} ~ inl{vbool{band{beq_int{'xm; 1297303345}; band{beq_int{'xa; 1}; lt_bool{0; 'xb}}}}} }
interactive tst_wf :
   [wf] sequent { <H> >- 'xm in int } --> [wf] sequent { <H> >- 'xa in int } --> [wf] sequent { <H> >- 'xb in int } -->
   sequent { <H> >- a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xa}; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{venc{'xb}; args_nil}}}; args_nil}}}; args_nil}}} in BTerm{0} }
interactive n4g_lt :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 't in int } --> [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 'i < 83 } --> sequent { <H> >- n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't} 'i = 'f 'i in int }
interactive n4g_rd :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 't in int } --> [wf] sequent { <H> >- 'o in int } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 0 <= 'o } --> sequent { <H> >- 'o +@ 6 < 83 } -->
   sequent { <H> >- n4_rd32{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}; 'o} = n4_rd32{'f; 'o} in int }
interactive n4_leafT1 :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 't in int } --> sequent { <H> >- n4_layf{'f} } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } --> sequent { <H> >- beq_int{n4_rd32{'f; 0}; 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{'f (67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8})); 1} = btrue in bool } --> sequent { <H> >- lt_bool{0; 't} = btrue in bool } -->
   sequent { <H> >- lupd{lupd{ltab{'f; 83}; 1; 0}; 2; 24} = ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83} in list{int} }
interactive n4_leafT2 :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 't in int } --> sequent { <H> >- n4_layf{'f} } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } -->
   sequent { <H> >- band{beq_int{n4_rd32{'f; 0}; 1297303345}; band{beq_int{'f (67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8})); 1}; lt_bool{0; 't}}} = bfalse in bool } -->
   sequent { <H> >- lupd{ltab{'f; 83}; 1; 2} = ltab{n4_fpost{n4_fset{'f; 83 +@ n4_rd32{'f; 4}; 't}}; 83} in list{int} }
interactive vb_false :
   [wf] sequent { <H> >- 'b in bool } --> sequent { <H> >- is_true{vbool{'b}} = bfalse in bool } --> sequent { <H> >- 'b = bfalse in bool }
interactive vb_true :
   [wf] sequent { <H> >- 'b in bool } --> sequent { <H> >- is_true{vbool{'b}} = btrue in bool } --> sequent { <H> >- 'b = btrue in bool }
interactive band_tl 'b2 :
   [wf] sequent { <H> >- 'b1 in bool } --> [wf] sequent { <H> >- 'b2 in bool } --> sequent { <H> >- band{'b1; 'b2} = btrue in bool } --> sequent { <H> >- 'b1 = btrue in bool }
interactive band_tr 'b1 :
   [wf] sequent { <H> >- 'b1 in bool } --> [wf] sequent { <H> >- 'b2 in bool } --> sequent { <H> >- band{'b1; 'b2} = btrue in bool } --> sequent { <H> >- 'b2 = btrue in bool }
interactive lt_bt :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } --> sequent { <H> >- lt_bool{'a; 'b} = btrue in bool } --> sequent { <H> >- 'a < 'b }
interactive sub1_ev :
   [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- aeval4{a_prim{sub_op; args_cons{venc{'y}; args_cons{num_b1{num_z}; args_nil}}}} ~ inl{venc{'y -@ 1}} }
(* n4_core's stages (DECLARATIONS 2026-11-10 stage split): the triple of the remaining program at each block boundary. *)
interactive n4_sD :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'xs in int } --> [wf] sequent { <H> >- 'xb in int } --> [wf] sequent { <H> >- 'cb in list{int} } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 'xs = n4_rd32{'f; 4} in int } --> sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } --> sequent { <H> >- n4J 0 'cb } -->
   sequent { <H> >- beq_int{n4_rd32{'f; 0}; 1297303345} = btrue in bool } --> sequent { <H> >- beq_int{'f (67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8})); 1} = btrue in bool } --> sequent { <H> >- lt_bool{0; 'xb} = btrue in bool } -->
   [wf] sequent { <H> >- e_eff{ty_cap; store_op; args_cons{capv{'pb}; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{venc{'xb}; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}} in BTerm{0} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'pb; 4; 'cb}}; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}}; e_eff{ty_cap; store_op; args_cons{capv{'pb}; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{venc{'xb}; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; n4Post{'f; 'p; 'l; 'pb}} }
interactive n4_sE 'xb :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'xb in int } --> [wf] sequent { <H> >- 'cb in list{int} } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } --> sequent { <H> >- n4J 0 'cb } -->
   sequent { <H> >- band{beq_int{n4_rd32{'f; 0}; 1297303345}; band{beq_int{'f (67 +@ ((n4_rd32{'f; 4} *@ 4) +@ n4_rd32{'f; 8})); 1}; lt_bool{0; 'xb}}} = bfalse in bool } --> sequent { <H> >- 0 <= 'xb } -->
   [wf] sequent { <H> >- e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{capv{'pb}; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}} in BTerm{0} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'pb; 4; 'cb}}; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{capv{'pb}; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}; n4Post{'f; 'p; 'l; 'pb}} }
interactive n4_sC :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'xm in int } --> [wf] sequent { <H> >- 'xs in int } --> [wf] sequent { <H> >- 'xt in int } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 'xm = n4_rd32{'f; 0} in int } --> sequent { <H> >- 'xs = n4_rd32{'f; 4} in int } --> sequent { <H> >- 'xt = n4_rd32{'f; 8} in int } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } -->
   [wf] sequent { <H> >- e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{venc{'xt}; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{venc{'xs}; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}} in BTerm{0} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}; e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{venc{'xt}; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{venc{'xs}; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}; n4Post{'f; 'p; 'l; 'pb}} }
interactive n4_sB :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'xm in int } --> [wf] sequent { <H> >- 'xs in int } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 'xm = n4_rd32{'f; 0} in int } --> sequent { <H> >- 'xs = n4_rd32{'f; 4} in int } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } -->
   [wf] sequent { <H> >- e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{venc{'xs}; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}} in BTerm{0} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}; e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{venc{'xs}; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{venc{'xs}; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{venc{'xs}; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}; n4Post{'f; 'p; 'l; 'pb}} }
interactive n4_sA :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'xm in int } -->
   sequent { <H> >- n4_layf{'f} } --> sequent { <H> >- 'xm = n4_rd32{'f; 0} in int } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } -->
   [wf] sequent { <H> >- e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}}}}}} in BTerm{0} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}; e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{capv{'p}; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{lockv{'l}; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{venc{'xm}; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{lockv{'l}; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{capv{'p}; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}}}}}}; n4Post{'f; 'p; 'l; 'pb}} }
interactive n4_core :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> sequent { <H> >- n4_layf{'f} } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{lrat{'p; 83; ltab{'f; 83}}}; islock{'l; 'pb; 4; 0}}; subst{subst{n4F; capv{'p}}; lockv{'l}}; n4Post{'f; 'p; 'l; 'pb}} }
(* n4_side's pieces (DECLARATIONS 2026-11-10 n4_side entry): the pure layout leaves the pre; the side's triple. *)
interactive triple4K_lrat_pure :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in nat } -->
   [wf] sequent { <H> >- 'c in list{int} } --> [wf] sequent { <H> >- 'phi in univ[1:l] } --> [wf] sequent { <H> >- 'B in AssnK } -->
   [wf] sequent { <H> >- 'e in BTerm{0} } --> [wf] sequent { <H> >- 'Q in BTerm{0} -> AssnK } -->
   sequent { <H>; x: 'phi >- triple4K{'J; starK{liftK{lrat{'p; 'n; 'c}}; 'B}; 'e; 'Q} } -->
   sequent { <H> >- triple4K{'J; starK{liftK{star{lrat{'p; 'n; 'c}; pure{'phi}}}; 'B}; 'e; 'Q} }
interactive n4_side :
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   sequent { <H> >- triple4K{n4J; starK{liftK{star{lrat{'p; 83; ltab{'f; 83}}; pure{n4_layf{'f}}}}; islock{'l; 'pb; 4; 0}}; subst{subst{n4F; capv{'p}}; lockv{'l}}; n4Post{'f; 'p; 'l; 'pb}} }

(* ---- N1-V (DECLARATIONS 40b7a923d; route refined 303ab33e5): l4reach at N1's symbolic start (n1prog, (s, k)), COMPUTED by one
   conversion; l4reach{16} = nil, and every terminal configuration of l4reach{0..15} returns venc{2}. *)
(* N1-V's building blocks (DECLARATIONS 40b7a923d route): l4succ one level at eff, par and ret (as l4succ_let_gen at let). *)
interactive_rw l4succ_eff_gen : ('o in Operator) -->
   l4succ{(e_eff{'ty; 'o; 'args; x. 'e['x]}, 'sk)} <-->
   opt2l{decide{argev4{'args}; vs. decide{effstep4{'o; 'vs; 'sk}; rs. inl{('e[fst{'rs}], snd{'rs})}; x. inr{it}}; x. inr{it}}}
interactive_rw l4succ_par_gen :
   l4succ{(e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}, 'sk)} <-->
   append{join4{'e1; 'e2; bind{x1. bind{x2. 'e['x1; 'x2]}}; 'sk};
      append{lmap{l4succ{('e1, 'sk)}; c1. (e_par{'t1; 't2; fst{'c1}; 'e2; x1, x2. 'e['x1; 'x2]}, snd{'c1})};
             lmap{l4succ{('e2, 'sk)}; c2. (e_par{'t1; 't2; 'e1; fst{'c2}; x1, x2. 'e['x1; 'x2]}, snd{'c2})}}}
interactive_rw l4succ_ret_gen :
   l4succ{(e_ret{'a}, 'sk)} <--> nil
(* every key N1's lookups compare is syntactically one term (rend{st_r{s}} or lfresh{fst{k}}) *)
interactive_rw beq_int_refl : ('a in int) --> beq_int{'a; 'a} <--> btrue
interactive n1prog_wf {| intro [] |} : sequent { <H> >- n1prog in BTerm{0} }
interactive n1v_r16 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- l4reach{16; (n1prog, ('s, 'k))} = nil in list{Cfg4} }
interactive n1v_past :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all n: nat. ('n >= 16 => l4reach{'n; (n1prog, ('s, 'k))} = nil in list{Cfg4}) }
(* the value N1 returns, as aeval4 reads it *)
interactive_rw n1v_aeval2 : aeval4{venc{2}} <--> inl{venc{2}}
(* the two well-formedness facts every n1v_at<i> branch needs *)
interactive n1v_goal_wf :
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- ("assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) Type }
interactive n1v_mem_wf :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- mem{'c; l4reach{'n; (n1prog, ('s, 'k))}; Cfg4} Type }
interactive n1v_at0 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{0; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at1 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{1; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at2 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{2; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at3 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{3; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at4 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{4; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at5 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{5; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at6 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{6; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at7 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{7; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at8 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{8; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at9 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{9; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at10 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{10; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at11 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{11; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at12 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{12; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at13 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{13; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at14 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{14; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1v_at15 :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all c: Cfg4. (mem{'c; l4reach{15; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
(* every n: n >= 16 by n1v_past, else n = i for one i in 0..15 *)
interactive n1v_all :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all n: nat. all c: Cfg4. (mem{'c; l4reach{'n; (n1prog, ('s, 'k))}; Cfg4} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }
interactive n1_v :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- all c: Cfg4. (reach4{(n1prog, ('s, 'k)); 'c} => "assert"{is_terminal{fst{'c}}} => retv4{fst{'c}} = inl{venc{2}} in BTerm{0} + unit) }

(* ---- N4-V (DECLARATIONS b1c9777c8, amended f52f40f43 and 395d5e0d9: every reachable par configuration, emits so far). n4prog is virl4_prog's l4_N4 byte for byte
   (l4/n4v/n4prog-check.py); n4em{c; j; p; f; sd}: side j of the par has emitted and its sender is sd. *)
define unfold_n4prog : n4prog <--> bind{lb. bind{w1. bind{w2. e_par{ty_cap; ty_cap; e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_z; args_nil}}; n. e_if{a_prim{le_op; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_cons{'n; args_nil}}}; e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b1{num_z}}; args_nil}}; magic0. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}; magic1. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b0{num_b1{num_z}}}; args_nil}}; magic2. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b1{num_b1{num_z}}}; args_nil}}; magic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'magic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'magic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'magic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'magic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; magic. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{'w1; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{'w1; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{'lb; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'magic; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w1; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w1; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}}}}}}}}}}}; e_eff{ty_cap; store_op; args_cons{'w1; args_cons{num_b1{num_z}; args_cons{num_b1{num_z}; args_nil}}}; w_x2. e_ret{'w_x2}}}}; e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_z; args_nil}}; n. e_if{a_prim{le_op; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_cons{'n; args_nil}}}; e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b1{num_z}}; args_nil}}; magic0. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}; magic1. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b0{num_b1{num_z}}}; args_nil}}; magic2. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b1{num_b1{num_z}}}; args_nil}}; magic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'magic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'magic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'magic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'magic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; magic. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. e_eff{ty_int; load_op; args_cons{'w2; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. e_eff{ty_int; load_op; args_cons{'w2; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. e_eff{ty_cap; acquire_op; args_cons{'lb; args_nil}; b. e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'magic; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b1; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w2; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}}}}; e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b; args_nil}}; r. e_eff{ty_cap; store_op; args_cons{'w2; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}}}}}}}}}}}}}}}}}}}}}; e_eff{ty_cap; store_op; args_cons{'w2; args_cons{num_b1{num_z}; args_cons{num_b1{num_z}; args_nil}}}; w_x2. e_ret{'w_x2}}}}; w1p, w2p. e_eff{ty_unit; free_op; args_cons{'w1p; args_nil}; u1. e_eff{ty_unit; free_op; args_cons{'w2p; args_nil}; u2. e_ret{a_unit}}}}}}}
define unfold_n4inpar : n4inpar{'e} <--> dest_bterm{'e; l, r. bfalse; d, op, st. is_same_op{'op; par_op}}
define unfold_n4side : n4side{'e; 'j} <-->
   dest_bterm{'e; l, r. 'e; d, op, st. ifthenelse{beq_int{'j; 1}; hd{tl{tl{'st}}}; hd{tl{tl{tl{'st}}}}}}
(* the pending PAY store: an eff of store_op whose FIRST argument is the side's own frame (capbase = p) and whose SECOND
   evaluates to 2 — F4's PAY store (CODE := 0 came just before it). Amended 11-10 10:46: without the frame test the bucket store
   at sender 2 (its second argument is the bucket index) matched too. *)
define unfold_n4pay : n4pay{'e; 'p} <-->
   dest_bterm{'e; l, r. bfalse; d, op, st. ifthenelse{is_same_op{'op; eff_op};
      dest_bterm{hd{tl{'st}}; l2, r2. bfalse; d2, o, st2. ifthenelse{is_same_op{'o; store_op};
         decide{argev4{hd{tl{tl{'st}}}}; vs. list_ind{'vs; bfalse; h, t, r. list_ind{'t; bfalse; h2, t2, r2.
            band{decide{capbase{'h}; q. beq_int{'q; 'p}; x. bfalse}; band{is_num{'h2}; beq_int{vdec{'h2}; 2}}}}}; x. bfalse}; bfalse}}; bfalse}}
define unfold_n4emd : n4emd{'e; 'c; 'p} <-->
   bor{n4pay{'e; 'p}; band{is_terminal{'e}; decide{st_load{'p; 1; fst{snd{'c}}}; r. beq_int{fst{'r}; 0}; x. bfalse}}}
define unfold_n4em : n4em{'c; 'j; 'p; 'f; 'sd} <-->
   ifthenelse{band{beq_int{n4_rd32{'f; 4}; 'sd}; n4emd{n4side{fst{'c}; 'j}; 'c; 'p}}; 1; 0}
(* ---- N4-V (heads 135-136): the chain, renamed from the probe's _m rules (tools l4/n4v, t30) *)
(* N4-V side-step building blocks (head 135): l4succ at a let of a ret, and at an if (as l4succ_eff_gen at eff). *)
interactive_rw l4succ_letret_gen :
   l4succ{(e_let{'ty; e_ret{'a}; x. 'e['x]}, 'sk)} <--> opt2l{decide{aeval4{'a}; v. inl{('e['v], 'sk)}; x. inr{it}}}
interactive_rw l4succ_if_gen :
   l4succ{(e_if{'a; 'e1; 'e2}, 'sk)} <-->
   opt2l{decide{aeval4{'a}; v. ifthenelse{is_true{'v}; inl{('e1, 'sk)}; ifthenelse{is_false{'v}; inl{('e2, 'sk)}; inr{it}}}; x. inr{it}}}
(* F4 as a chain of point definitions (gen_k.py; expansion check EQUAL) *)
define unfold_n4k27 : n4k27{'w} <--> e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_b1{num_z}; args_nil}}}; w_x2. e_ret{'w_x2}}
define unfold_n4k26 : n4k26{'w} <--> e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_b0{num_b1{num_z}}; args_nil}}}; w_x1. e_ret{'w_x1}}
define unfold_n4k25 : n4k25{'w; 'lb; 'b} <--> e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b; args_nil}}; r. n4k26{'w}}
define unfold_n4k24 : n4k24{'w_e3} <--> e_eff{ty_cap; store_op; args_cons{'w_e3; args_cons{num_b0{num_b1{num_z}}; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_nil}}}; w_f3. e_ret{'w_f3}}
define unfold_n4k23 : n4k23{'w} <--> e_eff{ty_cap; store_op; args_cons{'w; args_cons{num_b1{num_z}; args_cons{num_z; args_nil}}}; w_e3. n4k24{'w_e3}}
define unfold_n4k22 : n4k22{'w; 'lb; 'b1} <--> e_eff{ty_unit; release_op; args_cons{'lb; args_cons{'b1; args_nil}}; r. n4k23{'w}}
define unfold_n4k21 : n4k21{'w; 'lb; 'sender; 'b; 't} <--> e_eff{ty_cap; store_op; args_cons{'b; args_cons{'sender; args_cons{a_prim{sub_op; args_cons{'t; args_cons{num_b1{num_z}; args_nil}}}; args_nil}}}; b1. n4k22{'w; 'lb; 'b1}}
define unfold_n4k20 : n4k20{'w; 'lb; 'magic; 'sender; 'a; 'b; 't} <--> e_if{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'magic; args_cons{num_b1{num_b0{num_b0{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b1{num_b1{num_b0{num_b0{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b0{num_b1{num_b1{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}; args_nil}}}; args_cons{a_prim{and_op; args_cons{a_prim{eq_op; args_cons{'a; args_cons{num_b1{num_z}; args_nil}}}; args_cons{a_prim{lt_op; args_cons{num_z; args_cons{'t; args_nil}}}; args_nil}}}; args_nil}}}; n4k21{'w; 'lb; 'sender; 'b; 't}; n4k25{'w; 'lb; 'b}}
define unfold_n4k19 : n4k19{'w; 'lb; 'magic; 'sender; 'a; 'b} <--> e_eff{ty_int; load_op; args_cons{'b; args_cons{'sender; args_nil}}; t. n4k20{'w; 'lb; 'magic; 'sender; 'a; 'b; 't}}
define unfold_n4k18 : n4k18{'w; 'lb; 'magic; 'sender; 'a} <--> e_eff{ty_cap; acquire_op; args_cons{'lb; args_nil}; b. n4k19{'w; 'lb; 'magic; 'sender; 'a; 'b}}
define unfold_n4k17 : n4k17{'w; 'lb; 'magic; 'sender; 'topic} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{a_prim{add_op; args_cons{num_b1{num_b1{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{'sender; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}}; args_cons{'topic; args_nil}}}; args_nil}}}; args_nil}}; a. n4k18{'w; 'lb; 'magic; 'sender; 'a}}
define unfold_n4k16 : n4k16{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1; 'topic2; 'topic3} <--> e_let{ty_int; e_ret{a_prim{add_op; args_cons{'topic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'topic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'topic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'topic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; topic. n4k17{'w; 'lb; 'magic; 'sender; 'topic}}
define unfold_n4k15 : n4k15{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1; 'topic2} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b1{num_b1{num_z}}}}; args_nil}}; topic3. n4k16{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1; 'topic2; 'topic3}}
define unfold_n4k14 : n4k14{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic2. n4k15{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1; 'topic2}}
define unfold_n4k13 : n4k13{'w; 'lb; 'magic; 'sender; 'topic0} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b1{num_b1{num_z}}}}; args_nil}}; topic1. n4k14{'w; 'lb; 'magic; 'sender; 'topic0; 'topic1}}
define unfold_n4k12 : n4k12{'w; 'lb; 'magic; 'sender} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; topic0. n4k13{'w; 'lb; 'magic; 'sender; 'topic0}}
define unfold_n4k11 : n4k11{'w; 'lb; 'magic; 'sender0; 'sender1; 'sender2; 'sender3} <--> e_let{ty_int; e_ret{a_prim{add_op; args_cons{'sender0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'sender1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'sender2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'sender3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; sender. n4k12{'w; 'lb; 'magic; 'sender}}
define unfold_n4k10 : n4k10{'w; 'lb; 'magic; 'sender0; 'sender1; 'sender2} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b0{num_b1{num_z}}}}; args_nil}}; sender3. n4k11{'w; 'lb; 'magic; 'sender0; 'sender1; 'sender2; 'sender3}}
define unfold_n4k09 : n4k09{'w; 'lb; 'magic; 'sender0; 'sender1} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender2. n4k10{'w; 'lb; 'magic; 'sender0; 'sender1; 'sender2}}
define unfold_n4k08 : n4k08{'w; 'lb; 'magic; 'sender0} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b0{num_b1{num_z}}}}; args_nil}}; sender1. n4k09{'w; 'lb; 'magic; 'sender0; 'sender1}}
define unfold_n4k07 : n4k07{'w; 'lb; 'magic} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_b1{num_z}}}; args_nil}}; sender0. n4k08{'w; 'lb; 'magic; 'sender0}}
define unfold_n4k06 : n4k06{'w; 'lb; 'magic0; 'magic1; 'magic2; 'magic3} <--> e_let{ty_int; e_ret{a_prim{add_op; args_cons{'magic0; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}; args_cons{'magic1; args_nil}}}; args_cons{a_prim{add_op; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}; args_cons{'magic2; args_nil}}}; args_cons{a_prim{mul_op; args_cons{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b0{num_b1{num_z}}}}}}}}}}}}}}}}}}}}}}}}}; args_cons{'magic3; args_nil}}}; args_nil}}}; args_nil}}}; args_nil}}}}; magic. n4k07{'w; 'lb; 'magic}}
define unfold_n4k05 : n4k05{'w; 'lb; 'magic0; 'magic1; 'magic2} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b1{num_b1{num_z}}}; args_nil}}; magic3. n4k06{'w; 'lb; 'magic0; 'magic1; 'magic2; 'magic3}}
define unfold_n4k04 : n4k04{'w; 'lb; 'magic0; 'magic1} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b0{num_b1{num_z}}}; args_nil}}; magic2. n4k05{'w; 'lb; 'magic0; 'magic1; 'magic2}}
define unfold_n4k03 : n4k03{'w; 'lb; 'magic0} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b0{num_b0{num_b1{num_z}}}; args_nil}}; magic1. n4k04{'w; 'lb; 'magic0; 'magic1}}
define unfold_n4k02 : n4k02{'w; 'lb} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_b1{num_b1{num_z}}; args_nil}}; magic0. n4k03{'w; 'lb; 'magic0}}
define unfold_n4k01 : n4k01{'w; 'lb; 'n} <--> e_if{a_prim{le_op; args_cons{num_b0{num_b0{num_b0{num_b1{num_b1{num_z}}}}}; args_cons{'n; args_nil}}}; n4k02{'w; 'lb}; n4k27{'w}}
define unfold_n4k00 : n4k00{'w; 'lb} <--> e_eff{ty_int; load_op; args_cons{'w; args_cons{num_z; args_nil}}; n. n4k01{'w; 'lb; 'n}}
interactive_rw n4k_eq : n4F <--> bind{w. bind{lb. n4k00{'w; 'lb}}}
(* N4-V side steps (gen_steps.py) *)
interactive n4s00 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k00{capv{'p}; lockv{'l}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 0; 's} = inl{('f 0, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k00{capv{'p}; lockv{'l}}, ('s, 'k))} = (n4k01{capv{'p}; lockv{'l}; venc{'f 0}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s01T :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- (n4k01{capv{'p}; lockv{'l}; venc{'n}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lt_bool{24; 'n +@ 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k01{capv{'p}; lockv{'l}; venc{'n}}, ('s, 'k))} = (n4k02{capv{'p}; lockv{'l}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s01E :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- (n4k01{capv{'p}; lockv{'l}; venc{'n}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lt_bool{24; 'n +@ 1} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4k01{capv{'p}; lockv{'l}; venc{'n}}, ('s, 'k))} = (n4k27{capv{'p}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s02 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k02{capv{'p}; lockv{'l}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 3; 's} = inl{('f 3, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k02{capv{'p}; lockv{'l}}, ('s, 'k))} = (n4k03{capv{'p}; lockv{'l}; venc{'f 3}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s03 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'm0 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k03{capv{'p}; lockv{'l}; venc{'m0}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 4; 's} = inl{('f 4, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k03{capv{'p}; lockv{'l}; venc{'m0}}, ('s, 'k))} = (n4k04{capv{'p}; lockv{'l}; venc{'m0}; venc{'f 4}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s04 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'm0 in int } -->
   [wf] sequent { <H> >- 'm1 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k04{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 5; 's} = inl{('f 5, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k04{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}}, ('s, 'k))} = (n4k05{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'f 5}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s05 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'm0 in int } -->
   [wf] sequent { <H> >- 'm1 in int } -->
   [wf] sequent { <H> >- 'm2 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k05{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'m2}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 6; 's} = inl{('f 6, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k05{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'m2}}, ('s, 'k))} = (n4k06{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'m2}; venc{'f 6}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s06 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'm0 in int } -->
   [wf] sequent { <H> >- 'm1 in int } -->
   [wf] sequent { <H> >- 'm2 in int } -->
   [wf] sequent { <H> >- 'm3 in int } -->
   [wf] sequent { <H> >- (n4k06{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'m2}; venc{'m3}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4k06{capv{'p}; lockv{'l}; venc{'m0}; venc{'m1}; venc{'m2}; venc{'m3}}, ('s, 'k))} = (n4k07{capv{'p}; lockv{'l}; venc{('m0 +@ ((256 *@ 'm1) +@ ((65536 *@ 'm2) +@ (16777216 *@ 'm3))))}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s07 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k07{capv{'p}; lockv{'l}; venc{'mg}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 7; 's} = inl{('f 7, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k07{capv{'p}; lockv{'l}; venc{'mg}}, ('s, 'k))} = (n4k08{capv{'p}; lockv{'l}; venc{'mg}; venc{'f 7}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s08 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 's0 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k08{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 8; 's} = inl{('f 8, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k08{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}}, ('s, 'k))} = (n4k09{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'f 8}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s09 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 's0 in int } -->
   [wf] sequent { <H> >- 's1 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k09{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 9; 's} = inl{('f 9, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k09{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}}, ('s, 'k))} = (n4k10{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'f 9}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s10 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 's0 in int } -->
   [wf] sequent { <H> >- 's1 in int } -->
   [wf] sequent { <H> >- 's2 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k10{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'s2}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 10; 's} = inl{('f 10, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k10{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'s2}}, ('s, 'k))} = (n4k11{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'s2}; venc{'f 10}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s11 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 's0 in int } -->
   [wf] sequent { <H> >- 's1 in int } -->
   [wf] sequent { <H> >- 's2 in int } -->
   [wf] sequent { <H> >- 's3 in int } -->
   [wf] sequent { <H> >- (n4k11{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'s2}; venc{'s3}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4k11{capv{'p}; lockv{'l}; venc{'mg}; venc{'s0}; venc{'s1}; venc{'s2}; venc{'s3}}, ('s, 'k))} = (n4k12{capv{'p}; lockv{'l}; venc{'mg}; venc{('s0 +@ ((256 *@ 's1) +@ ((65536 *@ 's2) +@ (16777216 *@ 's3))))}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s12 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k12{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 11; 's} = inl{('f 11, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k12{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}}, ('s, 'k))} = (n4k13{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'f 11}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s13 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 't0 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k13{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 12; 's} = inl{('f 12, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k13{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}}, ('s, 'k))} = (n4k14{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'f 12}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s14 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 't0 in int } -->
   [wf] sequent { <H> >- 't1 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k14{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 13; 's} = inl{('f 13, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k14{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}}, ('s, 'k))} = (n4k15{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'f 13}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s15 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 't0 in int } -->
   [wf] sequent { <H> >- 't1 in int } -->
   [wf] sequent { <H> >- 't2 in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k15{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'t2}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 14; 's} = inl{('f 14, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k15{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'t2}}, ('s, 'k))} = (n4k16{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'t2}; venc{'f 14}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s16 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 't0 in int } -->
   [wf] sequent { <H> >- 't1 in int } -->
   [wf] sequent { <H> >- 't2 in int } -->
   [wf] sequent { <H> >- 't3 in int } -->
   [wf] sequent { <H> >- (n4k16{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'t2}; venc{'t3}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4k16{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'t0}; venc{'t1}; venc{'t2}; venc{'t3}}, ('s, 'k))} = (n4k17{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{('t0 +@ ((256 *@ 't1) +@ ((65536 *@ 't2) +@ (16777216 *@ 't3))))}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s17 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'tp in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4k17{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'tp}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; (67 +@ (('sd *@ 4) +@ 'tp)); 's} = inl{('f (67 +@ (('sd *@ 4) +@ 'tp)), 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k17{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'tp}}, ('s, 'k))} = (n4k18{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'f (67 +@ (('sd *@ 4) +@ 'tp))}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s18 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- (n4k18{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{0} in int + unit } -->
   sequent { <H> >- l4succ{(n4k18{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}}, ('s, 'k))} = (n4k19{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 1}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4s18B 'pb :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- (n4k18{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4k18{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}}, ('s, 'k))} = nil in list{Cfg4} }
interactive n4s19 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k19{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'pb; 'sd; 's} = inl{('beta, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4k19{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}}, ('s, 'k))} = (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20T :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{'a; 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k21{capv{'p}; lockv{'l}; venc{'sd}; capv{'pb}; venc{'beta}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E1 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{'a; 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E2 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{'a; 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E3 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{'a; 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E4 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{'a; 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E5 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{'a; 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E6 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{'a; 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s20E7 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'mg in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'a in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{'mg; 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{'a; 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4k20{capv{'p}; lockv{'l}; venc{'mg}; venc{'sd}; venc{'a}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4s21 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- (n4k21{capv{'p}; lockv{'l}; venc{'sd}; capv{'pb}; venc{'beta}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'pb; 'sd} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k21{capv{'p}; lockv{'l}; venc{'sd}; capv{'pb}; venc{'beta}}, ('s, 'k))} = (n4k22{capv{'p}; lockv{'l}; capv{'pb}}, ((lset{st_h{'s}; 'pb +@ 'sd; ('beta -@ 1)}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4s22 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- (n4k22{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4k22{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k))} = (n4k23{capv{'p}}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4s23 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- (n4k23{capv{'p}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k23{capv{'p}}, ('s, 'k))} = (n4k24{capv{'p}}, ((lset{st_h{'s}; 'p +@ 1; 0}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4s24 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- (n4k24{capv{'p}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 2} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k24{capv{'p}}, ('s, 'k))} = (e_ret{capv{'p}}, ((lset{st_h{'s}; 'p +@ 2; 24}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4s25 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- (n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4k25{capv{'p}; lockv{'l}; capv{'pb}}, ('s, 'k))} = (n4k26{capv{'p}}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4s26 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- (n4k26{capv{'p}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k26{capv{'p}}, ('s, 'k))} = (e_ret{capv{'p}}, ((lset{st_h{'s}; 'p +@ 1; 2}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4s27 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- (n4k27{capv{'p}}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4k27{capv{'p}}, ('s, 'k))} = (e_ret{capv{'p}}, ((lset{st_h{'s}; 'p +@ 1; 1}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
(* N4-V invariant definitions (gen_inv.py) *)
define unfold_n4st : n4st{'pc; 'f; 'p; 'l; 'pb; 'beta} <-->
   ifthenelse{beq_int{'pc; 0}; n4k00{capv{'p}; lockv{'l}}; ifthenelse{beq_int{'pc; 1}; n4k01{capv{'p}; lockv{'l}; venc{('f 0)}}; ifthenelse{beq_int{'pc; 2}; n4k02{capv{'p}; lockv{'l}}; ifthenelse{beq_int{'pc; 3}; n4k03{capv{'p}; lockv{'l}; venc{('f 3)}}; ifthenelse{beq_int{'pc; 4}; n4k04{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}}; ifthenelse{beq_int{'pc; 5}; n4k05{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}; venc{('f 5)}}; ifthenelse{beq_int{'pc; 6}; n4k06{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}; venc{('f 5)}; venc{('f 6)}}; ifthenelse{beq_int{'pc; 7}; n4k07{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}}; ifthenelse{beq_int{'pc; 8}; n4k08{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}}; ifthenelse{beq_int{'pc; 9}; n4k09{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}}; ifthenelse{beq_int{'pc; 10}; n4k10{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}; venc{('f 9)}}; ifthenelse{beq_int{'pc; 11}; n4k11{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}; venc{('f 9)}; venc{('f 10)}}; ifthenelse{beq_int{'pc; 12}; n4k12{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}}; ifthenelse{beq_int{'pc; 13}; n4k13{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}}; ifthenelse{beq_int{'pc; 14}; n4k14{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}}; ifthenelse{beq_int{'pc; 15}; n4k15{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}; venc{('f 13)}}; ifthenelse{beq_int{'pc; 16}; n4k16{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}; venc{('f 13)}; venc{('f 14)}}; ifthenelse{beq_int{'pc; 17}; n4k17{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{(('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))}}; ifthenelse{beq_int{'pc; 18}; n4k18{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}}; ifthenelse{beq_int{'pc; 19}; n4k19{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}; capv{'pb}}; ifthenelse{beq_int{'pc; 20}; n4k20{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}; capv{'pb}; venc{'beta}}; ifthenelse{beq_int{'pc; 21}; n4k21{capv{'p}; lockv{'l}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; capv{'pb}; venc{'beta}}; ifthenelse{beq_int{'pc; 22}; n4k22{capv{'p}; lockv{'l}; capv{'pb}}; ifthenelse{beq_int{'pc; 23}; n4k23{capv{'p}}; ifthenelse{beq_int{'pc; 24}; n4k24{capv{'p}}; ifthenelse{beq_int{'pc; 25}; n4k25{capv{'p}; lockv{'l}; capv{'pb}}; ifthenelse{beq_int{'pc; 26}; n4k26{capv{'p}}; ifthenelse{beq_int{'pc; 27}; n4k27{capv{'p}}; e_ret{capv{'p}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
define unfold_n4g : n4g{'pc; 'f} <--> ifthenelse{beq_int{'pc; 24}; n4_fset{'f; 1; 0}; ifthenelse{beq_int{'pc; 124}; n4_fset{n4_fset{'f; 1; 0}; 2; 24}; ifthenelse{beq_int{'pc; 126}; n4_fset{'f; 1; 2}; ifthenelse{beq_int{'pc; 127}; n4_fset{'f; 1; 1}; 'f}}}}
define unfold_n4cs : n4cs{'pc} <--> ifthenelse{beq_int{'pc; 19}; 1; ifthenelse{beq_int{'pc; 20}; 1; ifthenelse{beq_int{'pc; 21}; 1; ifthenelse{beq_int{'pc; 22}; 1; ifthenelse{beq_int{'pc; 25}; 1; 0}}}}}
define unfold_n4past : n4past{'pc} <--> ifthenelse{beq_int{'pc; 22}; 1; ifthenelse{beq_int{'pc; 23}; 1; ifthenelse{beq_int{'pc; 24}; 1; ifthenelse{beq_int{'pc; 124}; 1; 0}}}}
define unfold_n4pcok : n4pcok{'pc} <--> ifthenelse{beq_int{'pc; 0}; btrue; ifthenelse{beq_int{'pc; 1}; btrue; ifthenelse{beq_int{'pc; 2}; btrue; ifthenelse{beq_int{'pc; 3}; btrue; ifthenelse{beq_int{'pc; 4}; btrue; ifthenelse{beq_int{'pc; 5}; btrue; ifthenelse{beq_int{'pc; 6}; btrue; ifthenelse{beq_int{'pc; 7}; btrue; ifthenelse{beq_int{'pc; 8}; btrue; ifthenelse{beq_int{'pc; 9}; btrue; ifthenelse{beq_int{'pc; 10}; btrue; ifthenelse{beq_int{'pc; 11}; btrue; ifthenelse{beq_int{'pc; 12}; btrue; ifthenelse{beq_int{'pc; 13}; btrue; ifthenelse{beq_int{'pc; 14}; btrue; ifthenelse{beq_int{'pc; 15}; btrue; ifthenelse{beq_int{'pc; 16}; btrue; ifthenelse{beq_int{'pc; 17}; btrue; ifthenelse{beq_int{'pc; 18}; btrue; ifthenelse{beq_int{'pc; 19}; btrue; ifthenelse{beq_int{'pc; 20}; btrue; ifthenelse{beq_int{'pc; 21}; btrue; ifthenelse{beq_int{'pc; 22}; btrue; ifthenelse{beq_int{'pc; 23}; btrue; ifthenelse{beq_int{'pc; 24}; btrue; ifthenelse{beq_int{'pc; 25}; btrue; ifthenelse{beq_int{'pc; 26}; btrue; ifthenelse{beq_int{'pc; 27}; btrue; ifthenelse{beq_int{'pc; 124}; btrue; ifthenelse{beq_int{'pc; 126}; btrue; ifthenelse{beq_int{'pc; 127}; btrue; bfalse}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
define unfold_n4bk : n4bk{'tk; 'x1; 'f1; 'x2; 'f2} <--> lambda{i. (('tk 'i) -@ ('x1 *@ ifthenelse{beq_int{n4_rd32{'f1; 4}; 'i}; 1; 0})) -@ ('x2 *@ ifthenelse{beq_int{n4_rd32{'f2; 4}; 'i}; 1; 0})}
interactive_rw n4g_0 : n4g{0; 'f} <--> 'f
interactive_rw n4cs_0 : n4cs{0} <--> 0
interactive_rw n4past_0 : n4past{0} <--> 0
interactive_rw n4g_1 : n4g{1; 'f} <--> 'f
interactive_rw n4cs_1 : n4cs{1} <--> 0
interactive_rw n4past_1 : n4past{1} <--> 0
interactive_rw n4g_2 : n4g{2; 'f} <--> 'f
interactive_rw n4cs_2 : n4cs{2} <--> 0
interactive_rw n4past_2 : n4past{2} <--> 0
interactive_rw n4g_3 : n4g{3; 'f} <--> 'f
interactive_rw n4cs_3 : n4cs{3} <--> 0
interactive_rw n4past_3 : n4past{3} <--> 0
interactive_rw n4g_4 : n4g{4; 'f} <--> 'f
interactive_rw n4cs_4 : n4cs{4} <--> 0
interactive_rw n4past_4 : n4past{4} <--> 0
interactive_rw n4g_5 : n4g{5; 'f} <--> 'f
interactive_rw n4cs_5 : n4cs{5} <--> 0
interactive_rw n4past_5 : n4past{5} <--> 0
interactive_rw n4g_6 : n4g{6; 'f} <--> 'f
interactive_rw n4cs_6 : n4cs{6} <--> 0
interactive_rw n4past_6 : n4past{6} <--> 0
interactive_rw n4g_7 : n4g{7; 'f} <--> 'f
interactive_rw n4cs_7 : n4cs{7} <--> 0
interactive_rw n4past_7 : n4past{7} <--> 0
interactive_rw n4g_8 : n4g{8; 'f} <--> 'f
interactive_rw n4cs_8 : n4cs{8} <--> 0
interactive_rw n4past_8 : n4past{8} <--> 0
interactive_rw n4g_9 : n4g{9; 'f} <--> 'f
interactive_rw n4cs_9 : n4cs{9} <--> 0
interactive_rw n4past_9 : n4past{9} <--> 0
interactive_rw n4g_10 : n4g{10; 'f} <--> 'f
interactive_rw n4cs_10 : n4cs{10} <--> 0
interactive_rw n4past_10 : n4past{10} <--> 0
interactive_rw n4g_11 : n4g{11; 'f} <--> 'f
interactive_rw n4cs_11 : n4cs{11} <--> 0
interactive_rw n4past_11 : n4past{11} <--> 0
interactive_rw n4g_12 : n4g{12; 'f} <--> 'f
interactive_rw n4cs_12 : n4cs{12} <--> 0
interactive_rw n4past_12 : n4past{12} <--> 0
interactive_rw n4g_13 : n4g{13; 'f} <--> 'f
interactive_rw n4cs_13 : n4cs{13} <--> 0
interactive_rw n4past_13 : n4past{13} <--> 0
interactive_rw n4g_14 : n4g{14; 'f} <--> 'f
interactive_rw n4cs_14 : n4cs{14} <--> 0
interactive_rw n4past_14 : n4past{14} <--> 0
interactive_rw n4g_15 : n4g{15; 'f} <--> 'f
interactive_rw n4cs_15 : n4cs{15} <--> 0
interactive_rw n4past_15 : n4past{15} <--> 0
interactive_rw n4g_16 : n4g{16; 'f} <--> 'f
interactive_rw n4cs_16 : n4cs{16} <--> 0
interactive_rw n4past_16 : n4past{16} <--> 0
interactive_rw n4g_17 : n4g{17; 'f} <--> 'f
interactive_rw n4cs_17 : n4cs{17} <--> 0
interactive_rw n4past_17 : n4past{17} <--> 0
interactive_rw n4g_18 : n4g{18; 'f} <--> 'f
interactive_rw n4cs_18 : n4cs{18} <--> 0
interactive_rw n4past_18 : n4past{18} <--> 0
interactive_rw n4g_19 : n4g{19; 'f} <--> 'f
interactive_rw n4cs_19 : n4cs{19} <--> 1
interactive_rw n4past_19 : n4past{19} <--> 0
interactive_rw n4g_20 : n4g{20; 'f} <--> 'f
interactive_rw n4cs_20 : n4cs{20} <--> 1
interactive_rw n4past_20 : n4past{20} <--> 0
interactive_rw n4g_21 : n4g{21; 'f} <--> 'f
interactive_rw n4cs_21 : n4cs{21} <--> 1
interactive_rw n4past_21 : n4past{21} <--> 0
interactive_rw n4g_22 : n4g{22; 'f} <--> 'f
interactive_rw n4cs_22 : n4cs{22} <--> 1
interactive_rw n4past_22 : n4past{22} <--> 1
interactive_rw n4g_23 : n4g{23; 'f} <--> 'f
interactive_rw n4cs_23 : n4cs{23} <--> 0
interactive_rw n4past_23 : n4past{23} <--> 1
interactive_rw n4g_24 : n4g{24; 'f} <--> n4_fset{'f; 1; 0}
interactive_rw n4cs_24 : n4cs{24} <--> 0
interactive_rw n4past_24 : n4past{24} <--> 1
interactive_rw n4g_25 : n4g{25; 'f} <--> 'f
interactive_rw n4cs_25 : n4cs{25} <--> 1
interactive_rw n4past_25 : n4past{25} <--> 0
interactive_rw n4g_26 : n4g{26; 'f} <--> 'f
interactive_rw n4cs_26 : n4cs{26} <--> 0
interactive_rw n4past_26 : n4past{26} <--> 0
interactive_rw n4g_27 : n4g{27; 'f} <--> 'f
interactive_rw n4cs_27 : n4cs{27} <--> 0
interactive_rw n4past_27 : n4past{27} <--> 0
interactive_rw n4g_124 : n4g{124; 'f} <--> n4_fset{n4_fset{'f; 1; 0}; 2; 24}
interactive_rw n4cs_124 : n4cs{124} <--> 0
interactive_rw n4past_124 : n4past{124} <--> 1
interactive_rw n4g_126 : n4g{126; 'f} <--> n4_fset{'f; 1; 2}
interactive_rw n4cs_126 : n4cs{126} <--> 0
interactive_rw n4past_126 : n4past{126} <--> 0
interactive_rw n4g_127 : n4g{127; 'f} <--> n4_fset{'f; 1; 1}
interactive_rw n4cs_127 : n4cs{127} <--> 0
interactive_rw n4past_127 : n4past{127} <--> 0
interactive n4t00 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{0; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 0; 's} = inl{('f 0, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{0; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{1; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t01T :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{1; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{1; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{2; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t01E :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{1; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lt_bool{24; ('f 0) +@ 1} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4st{1; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{27; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t02 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{2; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 3; 's} = inl{('f 3, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{2; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{3; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t03 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{3; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 4; 's} = inl{('f 4, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{3; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{4; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t04 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{4; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 5; 's} = inl{('f 5, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{4; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{5; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t05 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{5; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 6; 's} = inl{('f 6, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{5; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{6; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t06 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{6; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4st{6; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{7; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t07 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{7; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 7; 's} = inl{('f 7, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{7; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{8; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t08 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{8; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 8; 's} = inl{('f 8, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{8; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{9; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t09 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{9; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 9; 's} = inl{('f 9, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{9; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{10; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t10 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{10; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 10; 's} = inl{('f 10, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{10; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{11; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t11 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{11; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4st{11; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{12; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t12 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{12; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 11; 's} = inl{('f 11, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{12; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{13; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t13 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{13; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 12; 's} = inl{('f 12, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{13; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{14; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t14 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{14; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 13; 's} = inl{('f 13, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{14; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{15; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t15 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{15; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; 14; 's} = inl{('f 14, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{15; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{16; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t16 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{16; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- l4succ{(n4st{16; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{17; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t17 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{17; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'p; (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))); 's} = inl{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))), 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{17; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{18; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t18 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{18; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{0} in int + unit } -->
   sequent { <H> >- l4succ{(n4st{18; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{19; 'f; 'p; 'l; 'pb; 'beta}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 1}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4t18B :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{18; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4st{18; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = nil in list{Cfg4} }
interactive n4t19 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'bv in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{19; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- st_load{'pb; (('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))); 's} = inl{('bv, 's)} in (int * Store) + unit } -->
   sequent { <H> >- l4succ{(n4st{19; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{20; 'f; 'p; 'l; 'pb; 'bv}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20T :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{21; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E1 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E2 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E3 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E4 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E5 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E6 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t20E7 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'beta} = bfalse in bool } -->
   sequent { <H> >- l4succ{(n4st{20; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) :: nil in list{Cfg4} }
interactive n4t21 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{21; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'pb; (('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{21; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{22; 'f; 'p; 'l; 'pb; 'beta}, ((lset{st_h{'s}; 'pb +@ (('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))); ('beta -@ 1)}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4t22 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{22; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4st{22; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{23; 'f; 'p; 'l; 'pb; 'beta}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4t23 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{23; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{23; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{24; 'f; 'p; 'l; 'pb; 'beta}, ((lset{st_h{'s}; 'p +@ 1; 0}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4t24 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{24; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 2} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{24; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{124; 'f; 'p; 'l; 'pb; 'beta}, ((lset{st_h{'s}; 'p +@ 2; 24}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4t25 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{1} in int + unit } -->
   sequent { <H> >- l4succ{(n4st{25; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{26; 'f; 'p; 'l; 'pb; 'beta}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4} }
interactive n4t26 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{26; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{26; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{126; 'f; 'p; 'l; 'pb; 'beta}, ((lset{st_h{'s}; 'p +@ 1; 2}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
interactive n4t27 :
   [wf] sequent { <H> >- 'p in int } -->
   [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'beta in int } -->
   [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- (n4st{27; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- inb{'s; 'p; 1} = btrue in bool } -->
   sequent { <H> >- l4succ{(n4st{27; 'f; 'p; 'l; 'pb; 'beta}, ('s, 'k))} = (n4st{127; 'f; 'p; 'l; 'pb; 'beta}, ((lset{st_h{'s}; 'p +@ 1; 1}, st_r{'s}), 'k)) :: nil in list{Cfg4} }
(* N4-V store frame (head 135): a region's read-back across a store, at the heap level (st_r is never written by a store). *)
interactive n4rb_inb 'n :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- inb{'s; 'p; 'i} = btrue in bool }
interactive n4rb_load 'n :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- st_load{'p; 'i; 's} = inl{('g 'i, 's)} in (int * Store) + unit }
interactive n4rb_same :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'c in int } --> [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- 0 <= 'c } --> sequent { <H> >- 'c < 'n } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{lset{st_h{'s}; 'p +@ 'c; 'v}; 'p +@ 'j} = inl{n4_fset{'g; 'c; 'v} 'j} in int + unit) }
interactive n4rb_other 'm :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'q in int } --> [wf] sequent { <H> >- 'm in int } -->
   [wf] sequent { <H> >- 'c in int } --> [wf] sequent { <H> >- 'v in int } --> [wf] sequent { <H> >- 'g in int -> int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- lget{st_r{'s}; 'q} = inl{'m} in int + unit } -->
   sequent { <H> >- "not"{'p = 'q in int} } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- 0 <= 'c } --> sequent { <H> >- 'c < 'm } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{lset{st_h{'s}; 'q +@ 'c; 'v}; 'p +@ 'j} = inl{'g 'j} in int + unit) }
interactive n4stok 'n :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'c in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'c } --> sequent { <H> >- 'c < 'n } -->
   sequent { <H> >- store_ok{(lset{st_h{'s}; 'p +@ 'c; 'v}, st_r{'s})} }
(* N4-V: the invariant's components on (s, k) (head 135) *)
define unfold_n4comp : n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} <-->
   store_ok{'s} & (lget{st_r{'s}; 'p1} = inl{83} in int + unit) & (all j: int. (0 <= 'j => 'j < 83 => lget{st_h{'s}; 'p1 +@ 'j} = inl{n4g{'pc1; 'f1} 'j} in int + unit)) & (lget{st_r{'s}; 'p2} = inl{83} in int + unit) & (all j: int. (0 <= 'j => 'j < 83 => lget{st_h{'s}; 'p2 +@ 'j} = inl{n4g{'pc2; 'f2} 'j} in int + unit)) & (lget{st_r{'s}; 'pb} = inl{4} in int + unit) & (all j: int. (0 <= 'j => 'j < 4 => lget{st_h{'s}; 'pb +@ 'j} = inl{n4bk{'tk; n4past{'pc1}; 'f1; n4past{'pc2}; 'f2} 'j} in int + unit)) & (lget{fst{'k}; 'l} = inl{'pb} in int + unit) & (lget{fst{snd{'k}}; 'l} = inl{n4cs{'pc1} +@ n4cs{'pc2}} in int + unit) & (n4cs{'pc1} +@ n4cs{'pc2} <= 1) & ("assert"{bor{beq_int{'pc1; 20}; beq_int{'pc1; 21}}} => 'b1 = n4bk{'tk; n4past{'pc1}; 'f1; n4past{'pc2}; 'f2} n4_rd32{'f1; 4} in int) & ("assert"{beq_int{'pc1; 21}} => 0 < 'b1) & ("assert"{bor{beq_int{'pc2; 20}; beq_int{'pc2; 21}}} => 'b2 = n4bk{'tk; n4past{'pc1}; 'f1; n4past{'pc2}; 'f2} n4_rd32{'f2; 4} in int) & ("assert"{beq_int{'pc2; 21}} => 0 < 'b2) & (all i: int. (0 <= 'i => 'i < 4 => 0 <= n4bk{'tk; n4past{'pc1}; 'f1; n4past{'pc2}; 'f2} 'i))
(* N4-V (head 136): each point's side term is a closed L4 term (one refine per point) *)
interactive n4stw0 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- n4k00{capv{'p}; lockv{'l}} in BTerm{0} }
interactive n4stw1 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k01{capv{'p}; lockv{'l}; venc{('f 0)}} in BTerm{0} }
interactive n4stw2 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   sequent { <H> >- n4k02{capv{'p}; lockv{'l}} in BTerm{0} }
interactive n4stw3 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k03{capv{'p}; lockv{'l}; venc{('f 3)}} in BTerm{0} }
interactive n4stw4 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k04{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}} in BTerm{0} }
interactive n4stw5 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k05{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}; venc{('f 5)}} in BTerm{0} }
interactive n4stw6 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k06{capv{'p}; lockv{'l}; venc{('f 3)}; venc{('f 4)}; venc{('f 5)}; venc{('f 6)}} in BTerm{0} }
interactive n4stw7 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k07{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}} in BTerm{0} }
interactive n4stw8 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k08{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}} in BTerm{0} }
interactive n4stw9 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k09{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}} in BTerm{0} }
interactive n4stw10 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k10{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}; venc{('f 9)}} in BTerm{0} }
interactive n4stw11 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k11{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{('f 7)}; venc{('f 8)}; venc{('f 9)}; venc{('f 10)}} in BTerm{0} }
interactive n4stw12 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k12{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}} in BTerm{0} }
interactive n4stw13 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k13{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}} in BTerm{0} }
interactive n4stw14 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k14{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}} in BTerm{0} }
interactive n4stw15 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k15{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}; venc{('f 13)}} in BTerm{0} }
interactive n4stw16 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k16{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f 11)}; venc{('f 12)}; venc{('f 13)}; venc{('f 14)}} in BTerm{0} }
interactive n4stw17 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k17{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{(('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14)))))}} in BTerm{0} }
interactive n4stw18 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k18{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}} in BTerm{0} }
interactive n4stw19 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k19{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}; capv{'pb}} in BTerm{0} }
interactive n4stw20 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'beta in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k20{capv{'p}; lockv{'l}; venc{(('f 3) +@ ((256 *@ ('f 4)) +@ ((65536 *@ ('f 5)) +@ (16777216 *@ ('f 6)))))}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; venc{('f (67 +@ (((('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10))))) *@ 4) +@ (('f 11) +@ ((256 *@ ('f 12)) +@ ((65536 *@ ('f 13)) +@ (16777216 *@ ('f 14))))))))}; capv{'pb}; venc{'beta}} in BTerm{0} }
interactive n4stw21 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'beta in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4k21{capv{'p}; lockv{'l}; venc{(('f 7) +@ ((256 *@ ('f 8)) +@ ((65536 *@ ('f 9)) +@ (16777216 *@ ('f 10)))))}; capv{'pb}; venc{'beta}} in BTerm{0} }
interactive n4stw22 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   sequent { <H> >- n4k22{capv{'p}; lockv{'l}; capv{'pb}} in BTerm{0} }
interactive n4stw23 :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- n4k23{capv{'p}} in BTerm{0} }
interactive n4stw24 :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- n4k24{capv{'p}} in BTerm{0} }
interactive n4stw25 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   sequent { <H> >- n4k25{capv{'p}; lockv{'l}; capv{'pb}} in BTerm{0} }
interactive n4stw26 :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- n4k26{capv{'p}} in BTerm{0} }
interactive n4stw27 :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- n4k27{capv{'p}} in BTerm{0} }
interactive n4stwret :
   [wf] sequent { <H> >- 'p in int } -->
   sequent { <H> >- e_ret{capv{'p}} in BTerm{0} }
interactive n4st_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'beta in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4st{'pc; 'f; 'p; 'l; 'pb; 'beta} in BTerm{0} }
interactive n4pcok_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc in int } -->
   sequent { <H> >- n4pcok{'pc} in bool }
interactive n4g_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- n4g{'pc; 'f} in int -> int }
interactive n4cs_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc in int } --> sequent { <H> >- n4cs{'pc} in int }
interactive n4past_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc in int } --> sequent { <H> >- n4past{'pc} in int }
interactive n4bk_wf {| intro [] |} :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'f1 in int -> int } -->
   [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   sequent { <H> >- n4bk{'tk; 'x1; 'f1; 'x2; 'f2} in int -> int }
interactive n4comp_wf {| intro [] |} :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} Type }
interactive n4p00 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{0; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 0; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{0; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p02 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{2; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 2; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{2; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{3; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 3; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p03 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{3; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 3; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{3; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{4; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 4; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p04 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{4; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 4; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{4; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{5; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 5; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p05 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{5; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 5; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{5; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{6; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 6; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p07 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{7; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 7; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{7; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{8; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 8; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p08 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{8; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 8; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{8; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{9; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 9; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p09 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{9; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 9; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{9; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{10; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 10; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p10 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{10; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 10; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{10; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{11; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 11; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p12 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{12; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 12; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{12; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{13; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 13; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p13 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{13; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 13; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{13; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{14; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 14; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p14 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{14; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 14; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{14; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{15; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 15; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p15 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{15; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 15; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{15; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{16; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 16; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p06 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{6; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 6; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{6; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{7; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 7; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p11 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{11; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 11; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{11; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{12; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 12; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p16 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{16; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 16; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{16; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{17; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 17; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p01T :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- lt_bool{24; ('f1 0) +@ 1} = btrue in bool } -->
   sequent { <H> >- (l4succ{(n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{2; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 2; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p01E :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- lt_bool{24; ('f1 0) +@ 1} = bfalse in bool } -->
   sequent { <H> >- (l4succ{(n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{27; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 27; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p17 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{17; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 17; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- (l4succ{(n4st{17; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 18; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p23 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{23; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } -->
   sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 23; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{23; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{24; 'f1; 'p1; 'l; 'pb; 'b1}, ((lset{st_h{'s}; 'p1 +@ 1; 0}, st_r{'s}), 'k)) :: nil in list{Cfg4}) & n4comp{(lset{st_h{'s}; 'p1 +@ 1; 0}, st_r{'s}); 'k; 'tk; 'pb; 'l; 24; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p24 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{24; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } -->
   sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 24; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{24; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{124; 'f1; 'p1; 'l; 'pb; 'b1}, ((lset{st_h{'s}; 'p1 +@ 2; 24}, st_r{'s}), 'k)) :: nil in list{Cfg4}) & n4comp{(lset{st_h{'s}; 'p1 +@ 2; 24}, st_r{'s}); 'k; 'tk; 'pb; 'l; 124; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p26 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{26; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } -->
   sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 26; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{26; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{126; 'f1; 'p1; 'l; 'pb; 'b1}, ((lset{st_h{'s}; 'p1 +@ 1; 2}, st_r{'s}), 'k)) :: nil in list{Cfg4}) & n4comp{(lset{st_h{'s}; 'p1 +@ 1; 2}, st_r{'s}); 'k; 'tk; 'pb; 'l; 126; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p27 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{27; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } -->
   sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 27; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{27; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{127; 'f1; 'p1; 'l; 'pb; 'b1}, ((lset{st_h{'s}; 'p1 +@ 1; 1}, st_r{'s}), 'k)) :: nil in list{Cfg4}) & n4comp{(lset{st_h{'s}; 'p1 +@ 1; 1}, st_r{'s}); 'k; 'tk; 'pb; 'l; 127; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4cs_nn :
   [wf] sequent { <H> >- 'pc in int } -->
   sequent { <H> >- 0 <= n4cs{'pc} }
interactive n4lk_set 'w :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'w in int } -->
   sequent { <H> >- lget{'h; 'a} = inl{'w} in int + unit } -->
   sequent { <H> >- lget{lset{'h; 'a; 'v}; 'a} = inl{'v} in int + unit }
interactive n4p18 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4cs{'pc2} = 0 in int } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 18; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{19; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 1}, snd{snd{'k}})))) :: nil in list{Cfg4}) & n4comp{'s; (fst{'k}, (lset{fst{snd{'k}}; 'l; 1}, snd{snd{'k}})); 'tk; 'pb; 'l; 19; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p22 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{22; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 22; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{22; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{23; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4}) & n4comp{'s; (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})); 'tk; 'pb; 'l; 23; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p25 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{26; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})))) :: nil in list{Cfg4}) & n4comp{'s; (fst{'k}, (lset{fst{snd{'k}}; 'l; 0}, snd{snd{'k}})); 'tk; 'pb; 'l; 26; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p18B :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4cs{'pc2} = 1 in int } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 18; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 18; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p19 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{19; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 19; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{19; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{20; 'f1; 'p1; 'l; 'pb; (n4bk{'tk; n4past{19}; 'f1; n4past{'pc2}; 'f2} (('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))))}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 20; (n4bk{'tk; n4past{19}; 'f1; n4past{'pc2}; 'f2} (('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10)))))); 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20T :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = btrue in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{21; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 21; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E1 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = btrue in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E2 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = btrue in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E3 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = bfalse in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E4 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = btrue in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E5 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = btrue in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = bfalse in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E6 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = btrue in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = bfalse in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
interactive n4p20E7 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- beq_int{(('f1 3) +@ ((256 *@ ('f1 4)) +@ ((65536 *@ ('f1 5)) +@ (16777216 *@ ('f1 6))))); 1297303345} = bfalse in bool } -->
   sequent { <H> >- beq_int{('f1 (67 +@ (((('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))) *@ 4) +@ (('f1 11) +@ ((256 *@ ('f1 12)) +@ ((65536 *@ ('f1 13)) +@ (16777216 *@ ('f1 14)))))))); 1} = bfalse in bool } -->
   sequent { <H> >- lt_bool{0; 'b1} = bfalse in bool } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) :: nil in list{Cfg4}) & n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
(* N4-V helpers for the bucket store (head 135) *)
interactive n4rb_ext 'g :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'g in int -> int } --> [wf] sequent { <H> >- 'g2 in int -> int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => 'g 'j = 'g2 'j in int) } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g2 'j} in int + unit) }
interactive n4cs_2021 :
   [wf] sequent { <H> >- 'pc in int } -->
   sequent { <H> >- "assert"{bor{beq_int{'pc; 20}; beq_int{'pc; 21}}} } -->
   sequent { <H> >- n4cs{'pc} = 1 in int }
interactive n4bk_dec :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'b in int } -->
   sequent { <H> >- 'b = n4bk{'tk; 0; 'f1; 'x2; 'f2} n4_rd32{'f1; 4} in int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 4 => n4_fset{n4bk{'tk; 0; 'f1; 'x2; 'f2}; n4_rd32{'f1; 4}; 'b -@ 1} 'j = n4bk{'tk; 1; 'f1; 'x2; 'f2} 'j in int) }
interactive n4bk_nn :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   [wf] sequent { <H> >- 'x2 in int } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => 0 <= n4bk{'tk; 0; 'f1; 'x2; 'f2} 'i) } -->
   sequent { <H> >- 0 < n4bk{'tk; 0; 'f1; 'x2; 'f2} n4_rd32{'f1; 4} } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => 0 <= n4bk{'tk; 1; 'f1; 'x2; 'f2} 'i) }
interactive n4rb_exth 'g :
   [wf] sequent { <H> >- 'h in Heap } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'g in int -> int } --> [wf] sequent { <H> >- 'g2 in int -> int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{'h; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => 'g 'j = 'g2 'j in int) } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{'h; 'p +@ 'j} = inl{'g2 'j} in int + unit) }
interactive n4rb_sext 'g :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'c in int } --> [wf] sequent { <H> >- 'v in int } -->
   [wf] sequent { <H> >- 'g in int -> int } --> [wf] sequent { <H> >- 'g2 in int -> int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{st_h{'s}; 'p +@ 'j} = inl{'g 'j} in int + unit) } -->
   sequent { <H> >- 0 <= 'c } --> sequent { <H> >- 'c < 'n } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => n4_fset{'g; 'c; 'v} 'j = 'g2 'j in int) } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 'n => lget{lset{st_h{'s}; 'p +@ 'c; 'v}; 'p +@ 'j} = inl{'g2 'j} in int + unit) }
interactive n4bk_dec2 :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   [wf] sequent { <H> >- 'x2 in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'c in int } -->
   sequent { <H> >- 'c = n4_rd32{'f1; 4} in int } -->
   sequent { <H> >- 'b = n4bk{'tk; 0; 'f1; 'x2; 'f2} n4_rd32{'f1; 4} in int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 4 => n4_fset{n4bk{'tk; 0; 'f1; 'x2; 'f2}; 'c; 'b -@ 1} 'j = n4bk{'tk; 1; 'f1; 'x2; 'f2} 'j in int) }
interactive n4p21 :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- (n4st{21; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } -->
   sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 21; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- (l4succ{(n4st{21; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))} = (n4st{22; 'f1; 'p1; 'l; 'pb; 'b1}, ((lset{st_h{'s}; 'pb +@ (('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))); ('b1 -@ 1)}, st_r{'s}), 'k)) :: nil in list{Cfg4}) & n4comp{(lset{st_h{'s}; 'pb +@ (('f1 7) +@ ((256 *@ ('f1 8)) +@ ((65536 *@ ('f1 9)) +@ (16777216 *@ ('f1 10))))); ('b1 -@ 1)}, st_r{'s}); 'k; 'tk; 'pb; 'l; 22; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} }
(* N4-V count (head 135): which points have emitted (n4emd), per literal pc *)
interactive n4em0 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{0; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em1 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{1; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em2 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{2; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em3 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{3; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em4 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{4; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em5 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{5; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em6 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{6; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em7 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{7; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em8 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{8; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em9 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{9; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em10 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{10; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em11 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{11; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em12 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{12; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em13 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{13; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em14 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{14; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em15 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{15; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em16 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{16; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em17 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{17; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em18 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{18; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em19 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{19; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em20 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{20; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em21 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- "not"{'pb = 'p in int} } -->
   sequent { <H> >- n4emd{n4st{21; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em22 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{22; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em23 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{23; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em24 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{24; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = btrue in bool }
interactive n4em25 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{25; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em26 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{26; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em27 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- n4emd{n4st{27; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em124 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- st_load{'p; 1; fst{snd{'c}}} = inl{(n4g{124; 'f} 1, fst{snd{'c}})} in (int * Store) + unit } -->
   sequent { <H> >- n4emd{n4st{124; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = btrue in bool }
interactive n4em126 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- st_load{'p; 1; fst{snd{'c}}} = inl{(n4g{126; 'f} 1, fst{snd{'c}})} in (int * Store) + unit } -->
   sequent { <H> >- n4emd{n4st{126; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
interactive n4em127 :
   [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'f in int -> int } -->
   sequent { <H> >- st_load{'p; 1; fst{snd{'c}}} = inl{(n4g{127; 'f} 1, fst{snd{'c}})} in (int * Store) + unit } -->
   sequent { <H> >- n4emd{n4st{127; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} = bfalse in bool }
(* N4-V count (head 135): one side's emitted indicator is bounded by its past flag at its sender *)
interactive n4em_le :
   [wf] sequent { <H> >- 'pc in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'sd in int } -->
   [wf] sequent { <H> >- 'f in int -> int } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- "assert"{n4pcok{'pc}} } -->
   sequent { <H> >- "not"{'pb = 'p in int} } -->
   sequent { <H> >- lget{st_r{fst{snd{'c}}}; 'p} = inl{83} in int + unit } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 83 => lget{st_h{fst{snd{'c}}}; 'p +@ 'j} = inl{n4g{'pc; 'f} 'j} in int + unit) } -->
   [wf] sequent { <H> >- fst{snd{'c}} in Store } -->
   sequent { <H> >- ifthenelse{band{beq_int{n4_rd32{'f; 4}; 'sd}; n4emd{n4st{'pc; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p}}; 1; 0}
      <= n4past{'pc} *@ ifthenelse{beq_int{n4_rd32{'f; 4}; 'sd}; 1; 0} }
(* N4-V symmetry (head 135): the components with the two sides exchanged *)
interactive n4bk_comm :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   [wf] sequent { <H> >- 'x1 in int } --> [wf] sequent { <H> >- 'x2 in int } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 4 => n4bk{'tk; 'x1; 'f1; 'x2; 'f2} 'j = n4bk{'tk; 'x2; 'f2; 'x1; 'f1} 'j in int) }
interactive n4comp_swap :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc2; 'b2; 'f2; 'p2; 'pc1; 'b1; 'f1; 'p1} }
(* N4-V (head 136): the side step at each literal pc (one refine each) *)
interactive n4cs01 :
   [wf] sequent { <H> >- 'pc in int } -->
   sequent { <H> >- n4cs{'pc} = 0 in int or n4cs{'pc} = 1 in int }
interactive n4sd0 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{0; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 0; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{0; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd1 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd2 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{2; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 2; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{2; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd3 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{3; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 3; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{3; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd4 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{4; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 4; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{4; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd5 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{5; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 5; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{5; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd6 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{6; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 6; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{6; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd7 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{7; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 7; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{7; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd8 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{8; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 8; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{8; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd9 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{9; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 9; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{9; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd10 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{10; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 10; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{10; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd11 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{11; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 11; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{11; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd12 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{12; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 12; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{12; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd13 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{13; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 13; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{13; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd14 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{14; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 14; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{14; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd15 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{15; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 15; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{15; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd16 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{16; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 16; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{16; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd17 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{17; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 17; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{17; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd18 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 18; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{18; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd19 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{19; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 19; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{19; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd20 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 20; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{20; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd21 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{21; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 21; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{21; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd22 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{22; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 22; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{22; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd23 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{23; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 23; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{23; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd24 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{24; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 24; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{24; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd25 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 25; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{25; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd26 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{26; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 26; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{26; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd27 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{27; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 27; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{27; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd124 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{124; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 124; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{124; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd126 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{126; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 126; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{126; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
interactive n4sd127 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{127; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 127; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{127; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
(* N4-V (head 136): wf of the invariant's components (intro), and ONE side step for every pc (31-way case over n4pXX) *)
interactive n4sd 'pc1 'b1 's 'k :
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'b2 in int } -->
   [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 'c1 in Cfg4 } -->
   [wf] sequent { <H> >- (n4st{'pc1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k)) in Cfg4 } -->
   sequent { <H> >- "assert"{n4pcok{'pc1}} } -->
   sequent { <H> >- n4_layf{'f1} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{'pc1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- exst pc: int. exst b: int. exst s1: Store. exst k1: Locks.
      ("assert"{n4pcok{'pc}} & ('c1 = (n4st{'pc; 'f1; 'p1; 'l; 'pb; 'b}, ('s1, 'k1)) in Cfg4) & n4comp{'s1; 'k1; 'tk; 'pb; 'l; 'pc; 'b; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}) }
(* N4-V (head 136): the invariant over configurations. The par shape is an EQUALITY in Cfg4 (a squiggle is a type only when it holds) *)
define unfold_n4j1 : n4j1{'v2} <--> e_eff{ty_unit; free_op; args_cons{'v2; args_nil}; u2. e_ret{a_unit}}
define unfold_n4cont : n4cont{'v1; 'v2} <--> e_eff{ty_unit; free_op; args_cons{'v1; args_nil}; u1. n4j1{'v2}}
define unfold_n4par : n4par{'pc1; 'b1; 'pc2; 'b2; 'f1; 'p1; 'f2; 'p2; 'l; 'pb} <-->
   e_par{ty_cap; ty_cap; n4st{'pc1; 'f1; 'p1; 'l; 'pb; 'b1}; n4st{'pc2; 'f2; 'p2; 'l; 'pb; 'b2}; w1p, w2p. n4cont{'w1p; 'w2p}}
define unfold_n4inv : n4inv{'c; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} <-->
   (exst pc1: int. exst b1: int. exst pc2: int. exst b2: int. exst s: Store. exst k: Locks.
      ("assert"{n4pcok{'pc1}} & "assert"{n4pcok{'pc2}} &
       ('c = (n4par{'pc1; 'b1; 'pc2; 'b2; 'f1; 'p1; 'f2; 'p2; 'l; 'pb}, ('s, 'k)) in Cfg4) &
       n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2}))
   or ((exst v1: BTerm{0}. exst v2: BTerm{0}. exst sk: Store * Locks. 'c = (n4cont{'v1; 'v2}, 'sk) in Cfg4)
   or ((exst v2: BTerm{0}. exst sk: Store * Locks. 'c = (n4j1{'v2}, 'sk) in Cfg4)
   or (exst sk: Store * Locks. 'c = (e_ret{a_unit}, 'sk) in Cfg4)))
interactive n4j1_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v2 in BTerm{0} } --> sequent { <H> >- n4j1{'v2} in BTerm{0} }
interactive n4cont_wf {| intro [] |} :
   [wf] sequent { <H> >- 'v1 in BTerm{0} } --> [wf] sequent { <H> >- 'v2 in BTerm{0} } --> sequent { <H> >- n4cont{'v1; 'v2} in BTerm{0} }
interactive n4contb_wf : sequent { <H> >- bind{x1. bind{x2. n4cont{'x1; 'x2}}} in BTerm }
interactive n4contd : sequent { <H> >- bdepth{bind{x1. bind{x2. n4cont{'x1; 'x2}}}} = 2 in nat }
interactive n4parz_wf :
   [wf] sequent { <H> >- 'z1 in BTerm{0} } --> [wf] sequent { <H> >- 'z2 in BTerm{0} } -->
   sequent { <H> >- e_par{ty_cap; ty_cap; 'z1; 'z2; w1p, w2p. n4cont{'w1p; 'w2p}} in BTerm{0} }
interactive n4par_wf {| intro [] |} :
   [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'pc2 in int } -->
   [wf] sequent { <H> >- 'b2 in int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'p1 in int } -->
   [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } -->
   sequent { <H> >- n4par{'pc1; 'b1; 'pc2; 'b2; 'f1; 'p1; 'f2; 'p2; 'l; 'pb} in BTerm{0} }
interactive n4inv_wf {| intro [] |} :
   [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'p1 in int } -->
   [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'p2 in int } -->
   sequent { <H> >- n4inv{'c; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} Type }
(* N4-V (head 136): the successor of an eff whose body ignores the result is that body (post-join steps J0 -> J1 -> J2) *)
interactive n4effm 'ty 'o 'args 'sk :
   [wf] sequent { <H> >- 'c1 in Cfg4 } --> [wf] sequent { <H> >- 'T in BTerm{0} } --> [wf] sequent { <H> >- 'sk in Store * Locks } -->
   [wf] sequent { <H> >- 'o in Operator } --> [wf] sequent { <H> >- 'args in BTerm{0} } -->
   sequent { <H> >- mem{'c1; l4succ{(e_eff{'ty; 'o; 'args; x. 'T}, 'sk)}; Cfg4} } -->
   sequent { <H> >- exst sk1: Store * Locks. 'c1 = ('T, 'sk1) in Cfg4 }
(* N4-V (head 136): INV is kept by every step; the par case by par_succ_e, one lemma per branch *)
interactive n4istJ 'v1 'v2 'sk :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'v1 in BTerm{0} } --> [wf] sequent { <H> >- 'v2 in BTerm{0} } --> [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- 'cn = (n4cont{'v1; 'v2}, 'sk) in Cfg4 } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istL 'c1 'pc1 'b1 'pc2 'b2 's 'k :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'c1 in Cfg4 } --> [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'pc2 in int } --> [wf] sequent { <H> >- 'b2 in int } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4_layf{'f1} } --> sequent { <H> >- n4_layf{'f2} } --> sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } --> sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } --> sequent { <H> >- "not"{'p1 = 'p2 in int} } --> sequent { <H> >- "not"{'pb = 'p2 in int} } --> sequent { <H> >- "assert"{n4pcok{'pc1}} } --> sequent { <H> >- "assert"{n4pcok{'pc2}} } --> sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c1; l4succ{(n4st{'pc1; 'f1; 'p1; 'l; 'pb; 'b1}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- 'cn = (e_par{ty_cap; ty_cap; fst{'c1}; n4st{'pc2; 'f2; 'p2; 'l; 'pb; 'b2}; w1p, w2p. n4cont{'w1p; 'w2p}}, snd{'c1}) in Cfg4 } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istR 'c2 'pc1 'b1 'pc2 'b2 's 'k :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'c2 in Cfg4 } --> [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'pc2 in int } --> [wf] sequent { <H> >- 'b2 in int } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4_layf{'f1} } --> sequent { <H> >- n4_layf{'f2} } --> sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } --> sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } --> sequent { <H> >- "not"{'p1 = 'p2 in int} } --> sequent { <H> >- "not"{'pb = 'p2 in int} } --> sequent { <H> >- "assert"{n4pcok{'pc1}} } --> sequent { <H> >- "assert"{n4pcok{'pc2}} } --> sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'c2; l4succ{(n4st{'pc2; 'f2; 'p2; 'l; 'pb; 'b2}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- 'cn = (e_par{ty_cap; ty_cap; n4st{'pc1; 'f1; 'p1; 'l; 'pb; 'b1}; fst{'c2}; w1p, w2p. n4cont{'w1p; 'w2p}}, snd{'c2}) in Cfg4 } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istA 'pc1 'b1 'pc2 'b2 's 'k :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pc1 in int } --> [wf] sequent { <H> >- 'b1 in int } --> [wf] sequent { <H> >- 'pc2 in int } --> [wf] sequent { <H> >- 'b2 in int } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4_layf{'f1} } --> sequent { <H> >- n4_layf{'f2} } --> sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } --> sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } --> sequent { <H> >- "not"{'p1 = 'p2 in int} } --> sequent { <H> >- "not"{'pb = 'p2 in int} } --> sequent { <H> >- "assert"{n4pcok{'pc1}} } --> sequent { <H> >- "assert"{n4pcok{'pc2}} } --> sequent { <H> >- n4comp{'s; 'k; 'tk; 'pb; 'l; 'pc1; 'b1; 'f1; 'p1; 'pc2; 'b2; 'f2; 'p2} } -->
   sequent { <H> >- mem{'cn; l4succ{(n4par{'pc1; 'b1; 'pc2; 'b2; 'f1; 'p1; 'f2; 'p2; 'l; 'pb}, ('s, 'k))}; Cfg4} } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istB 'v1 'v2 'sk :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'v1 in BTerm{0} } --> [wf] sequent { <H> >- 'v2 in BTerm{0} } --> [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- mem{'cn; l4succ{(n4cont{'v1; 'v2}, 'sk)}; Cfg4} } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istC 'v2 'sk :
   [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'v2 in BTerm{0} } --> [wf] sequent { <H> >- 'sk in Store * Locks } -->
   sequent { <H> >- mem{'cn; l4succ{(n4j1{'v2}, 'sk)}; Cfg4} } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
interactive n4istep 'c :
   [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'cn in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } -->
   sequent { <H> >- n4_layf{'f1} } --> sequent { <H> >- n4_layf{'f2} } -->
   sequent { <H> >- "not"{'p2 = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p1 in int} } -->
   sequent { <H> >- "not"{'p1 = 'pb in int} } --> sequent { <H> >- "not"{'p2 = 'pb in int} } -->
   sequent { <H> >- "not"{'p1 = 'p2 in int} } --> sequent { <H> >- "not"{'pb = 'p2 in int} } -->
   sequent { <H> >- n4inv{'c; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} } -->
   sequent { <H> >- mem{'cn; l4succ{'c}; Cfg4} } -->
   sequent { <H> >- n4inv{'cn; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
(* N4-V (head 136): the start. A successful load reads back the heap cell; INV at N4[l, p1, p2] from the declared hypotheses *)
interactive n4rbl 'n :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'i in int } --> [wf] sequent { <H> >- 'v in int } -->
   sequent { <H> >- lget{st_r{'s}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- 0 <= 'i } --> sequent { <H> >- 'i < 'n } -->
   sequent { <H> >- st_load{'p; 'i; 's} = inl{('v, 's)} in (int * Store) + unit } -->
   sequent { <H> >- lget{st_h{'s}; 'p +@ 'i} = inl{'v} in int + unit }
interactive n4bk00 :
   [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } -->
   [wf] sequent { <H> >- 'j in int } -->
   sequent { <H> >- n4bk{'tk; 0; 'f1; 0; 'f2} 'j = 'tk 'j in int }
interactive n4start :
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => 0 <= 'tk 'i) } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- lget{st_r{'s}; 'p1} = inl{83} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 83 => st_load{'p1; 'i; 's} = inl{('f1 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{st_r{'s}; 'p2} = inl{83} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 83 => st_load{'p2; 'i; 's} = inl{('f2 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{st_r{'s}; 'pb} = inl{4} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => st_load{'pb; 'i; 's} = inl{('tk 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{0} in int + unit } -->
   sequent { <H> >- n4inv{(subst{subst{subst{n4prog; lockv{'l}}; capv{'p1}}; capv{'p2}}, ('s, 'k)); 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} }
(* N4-V (head 136): the count at INV *)
interactive n4emdw :
   [wf] sequent { <H> >- 'pc in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'f in int -> int } -->
   [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- "assert"{n4pcok{'pc}} } --> sequent { <H> >- "not"{'pb = 'p in int} } -->
   sequent { <H> >- lget{st_r{fst{snd{'c}}}; 'p} = inl{83} in int + unit } -->
   sequent { <H> >- all j: int. (0 <= 'j => 'j < 83 => lget{st_h{fst{snd{'c}}}; 'p +@ 'j} = inl{n4g{'pc; 'f} 'j} in int + unit) } -->
   [wf] sequent { <H> >- fst{snd{'c}} in Store } -->
   sequent { <H> >- n4emd{n4st{'pc; 'f; 'p; 'l; 'pb; 'b}; 'c; 'p} in bool }
interactive n4sum_le 'b 'd :
   [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } --> [wf] sequent { <H> >- 'c in int } -->
   [wf] sequent { <H> >- 'd in int } --> [wf] sequent { <H> >- 'e in int } -->
   sequent { <H> >- 'a <= 'b } --> sequent { <H> >- 'c <= 'd } --> sequent { <H> >- 0 <= ('e -@ 'b) -@ 'd } -->
   sequent { <H> >- 'a +@ 'c <= 'e }
interactive n4cnt 'pb 'l :
   [wf] sequent { <H> >- 'c in Cfg4 } --> [wf] sequent { <H> >- 'tk in int -> int } --> [wf] sequent { <H> >- 'f1 in int -> int } -->
   [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'pb in int } --> [wf] sequent { <H> >- 'l in int } -->
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'sd in int } -->
   sequent { <H> >- 0 <= 'sd } --> sequent { <H> >- 'sd < 4 } -->
   sequent { <H> >- "not"{'pb = 'p1 in int} } --> sequent { <H> >- "not"{'pb = 'p2 in int} } -->
   sequent { <H> >- n4inv{'c; 'tk; 'pb; 'l; 'f1; 'p1; 'f2; 'p2} } -->
   sequent { <H> >- "assert"{n4inpar{fst{'c}}} } -->
   sequent { <H> >- n4em{'c; 1; 'p1; 'f1; 'sd} +@ n4em{'c; 2; 'p2; 'f2; 'sd} <= 'tk 'sd }
(* N4-V (head 136): a generic invariant over l4reach: true at the start and kept by every l4succ step => true at every reachable point *)
interactive n4rinv :
   [wf] sequent { <H> >- 'c0 in Cfg4 } -->
   [wf] sequent { <H>; c: Cfg4 >- 'I['c] Type } -->
   sequent { <H> >- 'I['c0] } -->
   sequent { <H> >- all c: Cfg4. ('I['c] => all c1: Cfg4. (mem{'c1; l4succ{'c}; Cfg4} => 'I['c1])) } -->
   sequent { <H> >- all n: nat. all c: Cfg4. (mem{'c; l4reach{'n; 'c0}; Cfg4} => 'I['c]) }
(* N4-V (head 136): the claim n4_v at the general start (DECLARATIONS, as amended 09:37 / 09:39 / 10:06 / 10:46) *)
interactive n4ne 's 'x 'y :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'a in int } --> [wf] sequent { <H> >- 'b in int } -->
   [wf] sequent { <H> >- 'x in int } --> [wf] sequent { <H> >- 'y in int } -->
   sequent { <H> >- lget{st_r{'s}; 'a} = inl{'x} in int + unit } -->
   sequent { <H> >- lget{st_r{'s}; 'b} = inl{'y} in int + unit } -->
   sequent { <H> >- "not"{'x = 'y in int} } -->
   sequent { <H> >- "not"{'a = 'b in int} }
interactive n4inpar_wf {| intro [] |} :
   [wf] sequent { <H> >- 'e in BTerm } --> sequent { <H> >- n4inpar{'e} in bool }
interactive n4_v 'pb :
   [wf] sequent { <H> >- 'f1 in int -> int } --> [wf] sequent { <H> >- 'f2 in int -> int } --> [wf] sequent { <H> >- 'tk in int -> int } -->
   [wf] sequent { <H> >- 'p1 in int } --> [wf] sequent { <H> >- 'p2 in int } --> [wf] sequent { <H> >- 'pb in int } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   sequent { <H> >- n4_layf{'f1} } --> sequent { <H> >- n4_layf{'f2} } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => 0 <= 'tk 'i) } -->
   sequent { <H> >- "not"{'p1 = 'p2 in int} } -->
   sequent { <H> >- store_ok{'s} } -->
   sequent { <H> >- lget{st_r{'s}; 'p1} = inl{83} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 83 => st_load{'p1; 'i; 's} = inl{('f1 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{st_r{'s}; 'p2} = inl{83} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 83 => st_load{'p2; 'i; 's} = inl{('f2 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{st_r{'s}; 'pb} = inl{4} in int + unit } -->
   sequent { <H> >- all i: int. (0 <= 'i => 'i < 4 => st_load{'pb; 'i; 's} = inl{('tk 'i, 's)} in (int * Store) + unit) } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'pb} in int + unit } -->
   sequent { <H> >- lget{fst{snd{'k}}; 'l} = inl{0} in int + unit } -->
   sequent { <H> >- all c: Cfg4. (reach4{(subst{subst{subst{n4prog; lockv{'l}}; capv{'p1}}; capv{'p2}}, ('s, 'k)); 'c} =>
      "assert"{n4inpar{fst{'c}}} => all sd: int. (0 <= 'sd => 'sd < 4 =>
      n4em{'c; 1; 'p1; 'f1; 'sd} +@ n4em{'c; 2; 'p2; 'f2; 'sd} <= 'tk 'sd)) }

(* ---- N3's refutation (DECLARATIONS-L4 2026-11-10 16:04, e8cb92f88): the route through adeq4K at the empty start; n3su/n3fr are generic
   (a free lock's invariant holds of the contents the whole store has in its region). Tools l4/n3/. *)
(* {emp} N3 {_. True} has no triple4K at inv(v) := v >= 0.
   n3prog is virl4_prog's l4_N3 byte for byte with its one ty_lock read as ty_lock4 (l4/n3/n3prog-check.py). *)
define unfold_n3prog : n3prog <--> e_eff{ty_cap; alloc_op; args_cons{num_b1{num_z}; args_nil}; c. e_eff{ty_cap; store_op; args_cons{'c; args_cons{num_z; args_cons{num_z; args_nil}}}; c1. e_eff{ty_lock4; newlock_op; args_cons{'c1; args_cons{num_z; args_nil}}; l. e_eff{ty_cap; acquire_op; args_cons{'l; args_nil}; d. e_eff{ty_cap; store_op; args_cons{'d; args_cons{num_z; args_cons{num_neg{num_b1{num_z}}; args_nil}}}; d1. e_eff{ty_unit; release_op; args_cons{'l; args_cons{'d1; args_nil}}; u. e_ret{'u}}}}}}}
define unfold_n3J : n3J <--> lambda{i. lambda{c. exst v: int. ('c = 'v :: nil in list{int} & 0 <= 'v)}}
define unfold_n3Q : n3Q <--> lambda{v. lambda{g. lambda{s. "true"}}}

define unfold_n3T : n3T <--> (e_ret{a_unit}, ((((0, (0 -@ 1)) :: nil), ((0, 1) :: nil)), (((0, 0) :: nil), (((0, 0) :: nil), ((0, 0) :: nil)))))
interactive n3prog_wf {| intro [] |} : sequent { <H> >- n3prog in BTerm{0} }
interactive n3J_wf {| intro [] |} : sequent { <H> >- n3J in InvT }
interactive n3Q_wf {| intro [] |} : sequent { <H> >- n3Q in BTerm{0} -> AssnK }
interactive n3T_wf {| intro [] |} : sequent { <H> >- n3T in Cfg4 }
interactive n3_r6 : sequent { <H> >- l4reach{6; (n3prog, (st0, lk0))} = n3T :: nil in list{Cfg4} }

interactive n3su 's1 'sf :
   [wf] sequent { <H> >- 's0 in Store } --> [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 'si in Store } -->
   [wf] sequent { <H> >- 'sf in Store } -->
   sequent { <H> >- st_union3{'s0; 's1; 'si; 'sf} } -->
   sequent { <H> >- (all a: int. all v: int. (lget{st_h{'si}; 'a} = inl{'v} in int + unit => lget{st_h{'s0}; 'a} = inl{'v} in int + unit)) &
                    (all q: int. all m: int. (lget{st_r{'si}; 'q} = inl{'m} in int + unit => lget{st_r{'s0}; 'q} = inl{'m} in int + unit)) }

interactive n3fr 'k 's0 'si 's1 'sf 'l 'p 'n :
   [wf] sequent { <H> >- 'J in InvT } --> [wf] sequent { <H> >- 'k in Locks } --> [wf] sequent { <H> >- 's0 in Store } -->
   [wf] sequent { <H> >- 's1 in Store } --> [wf] sequent { <H> >- 'si in Store } --> [wf] sequent { <H> >- 'sf in Store } -->
   [wf] sequent { <H> >- 'l in int } --> [wf] sequent { <H> >- 'p in int } --> [wf] sequent { <H> >- 'n in int } -->
   [wf] sequent { <H> >- 'c in list{int} } -->
   sequent { <H> >- invs{'J; 'k; 'si} } --> sequent { <H> >- st_union3{'s0; 's1; 'si; 'sf} } --> sequent { <H> >- lkfree{'k; 'l} } -->
   sequent { <H> >- lget{fst{'k}; 'l} = inl{'p} in int + unit } --> sequent { <H> >- lget{st_r{'s0}; 'p} = inl{'n} in int + unit } -->
   sequent { <H> >- rcont{st_h{'s0}; 'p; 'n} = inl{'c} in list{int} + unit } -->
   sequent { <H> >- exst i: int. ('J 'i 'c) }

interactive n3ok : sequent { <H> >- store_ok{st0} }
interactive n3inv0 : sequent { <H> >- invs{n3J; lk0; st0} }
interactive n3h0 : sequent { <H> >- holdsK{liftK{emp}; nil; st0} }
interactive n3u0 : sequent { <H> >- st_union3{st0; st0; st0; st0} }
interactive n3memwf {| intro [] |} :
   [wf] sequent { <H> >- 's in Store } --> [wf] sequent { <H> >- 'k in Locks } -->
   [wf] sequent { <H> >- 'n in nat } --> [wf] sequent { <H> >- 'c in Cfg4 } -->
   sequent { <H> >- mem{'c; l4reach{'n; (n3prog, ('s, 'k))}; Cfg4} Type }
interactive n3_reach : sequent { <H> >- reach4{(n3prog, (st0, lk0)); n3T} }

interactive n3_nt : sequent { <H> >- "not"{triple4K{n3J; liftK{emp}; n3prog; n3Q}} }
