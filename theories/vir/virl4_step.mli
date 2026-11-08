(* O95 VIR L4, the MetaPRL arm: the interleaving small-step semantics (OBJECT-L4 H3 (a); DECLARATIONS-L4 F2). *)
extends Virl4_sig
extends Virl2_step

declare lockv{'l}
declare lockid{'c}
declare e_par{'t1; 't2; 'e1; 'e2; x1, x2. 'e['x1; 'x2]}
declare aeval4{'t}
declare argev4{'al}
declare Locks
declare lfresh{'b}
declare lockop{'o; 'vs; 's; 'k}
declare is_lockop{'o}
declare blocks4{'o; 'vs; 'k}
declare effstep4{'o; 'vs; 'sk}
declare opt2l{'x}
declare lmap{'l; c. 'F['c]}
declare cmap{'l; c. 'F['c]}
declare retv4{'e}
declare join4{'e1; 'e2; 'b; 'sk}
declare l4succ{'c}
declare fault4{'c}
declare Cfg4
declare l4reach{'n; 'c}
declare reach4{'c; 'c1}
declare lk0
declare l4blk{'c}
declare l4t1
declare l4t2
declare l4t3
declare l4t4
