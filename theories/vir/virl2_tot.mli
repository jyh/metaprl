(* O95 VIR L2, the MetaPRL arm: totality of the L2 functions on closed terms (the wf the triple needs). *)
extends Virl2_assert
extends Virl1_tot4

rule effop0_wf :
   [wf] sequent { <H> >- 'o in Operator } -->
   [wf] sequent { <H> >- 'vs in list{BTerm{0}} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- effop{'o; 'vs; 's} in (BTerm{0} * Store) + unit }

rule l2step0_wf :
   [wf] sequent { <H> >- 'e in BTerm{0} } -->
   [wf] sequent { <H> >- 's in Store } -->
   sequent { <H> >- l2step{('e, 's)} in (BTerm{0} * Store) + unit }
