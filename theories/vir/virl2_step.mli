(* O95 VIR L2, the MetaPRL arm: the small-step semantics on configurations (OBJECT-L2 s3; DECLARATIONS D2). *)
extends Virl2_store
extends Virl1_step

declare capv{'p}
declare a_unit
declare capbase{'c}
declare aeval2{'t}
declare argev{'al}
declare effop{'o; 'vs; 's}
declare l2step{'c}
declare l2iter{'n; 'c}
declare is_fault{'c}
declare reach{'c; 'c1}
declare st0
declare l2run{'n; 'c}
declare l2t1
declare l2t2
declare l2t3
declare l1of{'vs; a. 'F['a]}
declare l2of{'vs; a, b. 'F['a; 'b]}
declare l3of{'vs; a, b, c. 'F['a; 'b; 'c]}
