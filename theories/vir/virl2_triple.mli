(* O95 VIR L2, the MetaPRL arm: the program logic, defined semantically from the step (OBJECT-L2 s5; DECLARATIONS D6). *)
extends Virl2_tot

declare retv{'e}
declare bl1of{'vs; a. 'F['a]}
declare bl2of{'vs; a, b. 'F['a; 'b]}
declare bl3of{'vs; a, b, c. 'F['a; 'b; 'c]}
declare ifault_op{'o; 'vs; 's}
declare ifault2{'e; 'sg}
declare is_ifault{'c}
declare triple{'P; 'e; 'Q}
declare triple_i{'P; 'e; 'Q}
