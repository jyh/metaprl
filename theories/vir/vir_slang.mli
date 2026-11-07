(* O95 VIR SLang (amend-20), the MetaPRL arm: a SORTED language over a signature, by CONSTRUCTION (generic: names no L1 operator, SL3). *)
extends Itt_hoas_destterm
extends Itt_image2
extends Itt_tunion
extends Itt_list2

declare SEntry
declare SSig
declare sop{'e}
declare ssort{'e}
declare sshape{'e}
declare sdepths{'sh}
declare ssig_wf{'ssig}
declare SKids{s. 'X['s]; 'sh; 'd}
declare kidl{'kids; 'sh}
declare SDomV{'vs; 's}
declare SDomN{'ssig; s. 'X['s]; 's}
declare SDom{'ssig; 'vs; s. 'X['s]; 's}
declare smk{'x}
declare SBT{'ssig; 'vs; 'n; 's}
declare SLang{'ssig; 'vs; 's}
declare SAll{'kids; 'sh; a, k. 'P['a; 'k]}
