import Q5Bounds.Q5.Lower.Frontend.CodeMappedCleanStart

/-! # The singleton labels and children of a mapped name -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T get pad ap carry comp Site named)
open SetArithmetic (rename two)
open GraphKit (depth depth_rename)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done)
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Symmetry.Image (Keeps)
open Reverse (symmetric reverseAt reverseUse)
open Decide
open Foundation.Chain (box eval evalDepth carryEval)
open Line.Ground (inductionF beforeF progressiveF)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {F G M N C D x y z c a b p q S W κ L : Fin n}

private theorem fromTagged (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (single : Pf Γ (doubleton z z c) 0)
    (tag : Pf Γ (tagged F c b p q) 0) : Pf Γ (.mem z C) (2^101+16) := by
  have t := Hit.mk tag ((tagDepth ..).le.trans (by decide))
  have m := Hit.mk k (of_decide_eq_true rfl)
  have l := Hit.mk old (of_decide_eq_true rfl)
  have v : Pf Γ (.mem q C) (2^101+3) := ((l.atSlot q).ap t.right.left.pf).pf
  have i : Pf Γ (.mem p C) (2^101+4) :=
    ((((m.atSlot p).atSlot q).ap t.right.right.pf).ap v).pf
  have eq := Order.singletonOut (pad single (by decide)) (E.leftMem (pad t.left.pf (by decide)))
  exact pad (ap (E.mem eq (E.refl C)) i) (by decide)

private theorem singleton (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (l : Pf Γ (label F c b) 48)
    (single : Pf Γ (doubleton z z c) 0) : Pf Γ (.mem z C) (2^101+112) := by
  have test : Pf Γ (ex (doubleton 0 0 c.succ)) 12 :=
    Deriv.exI z single (of_decide_eq_true rfl)
  have t : Pf Γ (taggedAt F c b) 88 :=
    mustMatch (P:=taggedAt F c b) (Q:=.eq c b) l test
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  refine openPair (Q:=.mem z C) t (of_decide_eq_true rfl) (of_decide_eq_true rfl) (e:=2^101+16) ?_
  intro Δ i h
  exact fromTagged (z:=z.succ.succ) (C:=C.succ.succ) (b:=b.succ.succ) (F:=F.succ.succ)
    (p:=1) (q:=0) (c:=c.succ.succ) (E.map i)
    (carry i k) (carry i old) (carry i single) h

theorem labelBack (E : EqEnv Γ) (k : Pf Γ (back F C) 0)
    (old : Pf Γ (Live.label C b) (2^101)) (l : Pf Γ (label F c b) 48) :
    Pf Γ (Live.label C c) (2^101+118) := by
  let i := Order.added (doubleton 0 0 c.succ) Γ
  have a := singleton (z:=0) (C:=C.succ) (b:=b.succ) (F:=F.succ) (c:=c.succ)
    (E.map i) (carry i k) (carry i old) (carry i l) (get List.mem_cons_self)
  exact a.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem closeLinks (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (old : Pf Γ (named w y) 512)
    (step : Pf Γ (cleanAt G w.names x) 307)
    (h : Pf Γ (links G F y x c a b) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names x c) (2^102) := by
  have t := Hit.mk h ((linksDepth ..).trans (by decide))
  have i := plusHyp Γ (entry y a b)
  have oldRow := Live.oldRow (x:=y) (y:=a) (c:=b) (data.map i)
    (extra _ old) (get List.mem_cons_self)
  have u : Pf Γ (Family.entryClauses w.carrier w.names a b) (2^100+4148) :=
    oldRow.inlineProof t.left.pf
  have name : Pf Γ (.mem a w.names) (2^100+4172) := u.left (of_decide_eq_true rfl)
  have tag : Pf Γ (Live.label w.carrier b) (2^101) :=
    pad (u.right (of_decide_eq_true rfl)) (by decide)
  have v := Hit.mk step (of_decide_eq_true rfl)
  have result : Pf Γ (.mem x w.names) (2^100+4173) :=
    (((v.atSlot a).ap t.right.left.pf).ap name).pf
  have label := labelBack data.high.ground.equality k tag t.right.right.pf
  exact pad (result.andI label (of_decide_eq_true rfl)) (by decide)

theorem carryPrevious (i : Force.extend f Γ Δ) (ih : Pf Γ (previous G N z) 0) :
    Pf Δ (previous (f G) (f N) (f z)) 0 := by
  have t := carry i ih
  rw [previous,Foundation.Chain.mapEval,SetArithmetic.two_map] at t
  exact t

private theorem readOutputs (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (old : Pf Γ (named w y) 0)
    (step : Pf Γ (cleanAt G w.names x) 307)
    (out : Pf Γ (outputs G F y x c) 14000) :
    Pf Γ (Family.entryClauses w.carrier w.names x c) (2^140) := by
  unfold outputs at out
  refine pad (openPair (Q:=Family.entryClauses w.carrier w.names x c) out
    (e:=2^102) ((linksDepth ..).trans (by decide)) (of_decide_eq_true rfl) ?_) (by decide)
  intro Θ j h
  have u : Pf Θ (named (w.map (Fin.succ ∘ Fin.succ)) y.succ.succ) 512 :=
    pad (carry j old) (by decide)
  have l : Pf Θ (cleanAt G.succ.succ w.names.succ.succ x.succ.succ) 307 := carry j step
  exact closeLinks (y:=y.succ.succ) (x:=x.succ.succ) (c:=c.succ.succ)
    (G:=G.succ.succ) (F:=F.succ.succ) (a:=1) (b:=0)
    (data.map j) (carry j k) u l h

theorem rows (data : FamilySite.Data Γ w W κ L p M)
    (k : Pf Γ (back F w.carrier) 0) (g : Pf Γ (graph .name G M F) 0)
    (m : Pf Γ (entry G z y) 0) (old : Pf Γ (named w y) 0)
    (ih : Pf Γ (previous G w.names z) 0) : Live.Rows Γ w z := by
  intro t Δ f i u v e
  have A := data.map i
  have m' := carry i m
  rw [Order.renameEntry] at m'
  have b : Pf Δ (outputs (f G) (f F) (f y) u v) 14000 :=
    atRow A.high.ground.equality (carryGraph i g)
      (y:=f z) (z:=f y) (x:=u) (c:=v) (pad m' (by decide)) (pad e (by decide))
  have step := lowerClean (x:=u) (c:=v) A.high.ground.equality (carryPrevious i ih) e
  exact readOutputs (y:=f y) (F:=f F) A (carry i k) (carry i old) step b

open Atoms.Equation (Unions)
open Foundation.Chain (trim joinBox splitBox)

private theorem mappedName (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ih : Pf Γ (previous G w.names z) 0)
    (m : Pf Γ (entry G z y) 0) (old : Pf Γ (named w y) 0) :
    Pf Γ (named w z) (2^142) := by
  have r := readEntry data.high.ground.equality g (pad m (by decide))
  have p := Hit.mk r ((reportSmall ..).trans (by decide))
  exact Live.ofRows data pair unions (rows data k g m old ih) (pad p.left.pf (by decide))

attribute [local irreducible] graph

set_option maxHeartbeats 210000 in
private theorem atEndpoint (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ih : Pf Γ (previous G w.names z) 0) :
    Pf Γ (cleanAt G w.names z) (2^142+8) := by
  let P := entry G.succ z.succ 0
  let Q := HF.Formula.mem 0 w.names.succ
  let Δ := Q :: P :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Δ := fun _ m => .tail _ (.tail _ (List.mem_map_of_mem m))
  have ih' : Pf Δ (previous G.succ w.names.succ z.succ) 0 := carryPrevious i ih
  have g' : Pf Δ (graph .name G.succ M.succ F.succ) 0 := carryGraph i g
  have k' : Pf Δ (back F.succ w.carrier.succ) 0 := carry i k
  have e : Pf Δ (entry G.succ z.succ 0) 0 := get (.tail _ List.mem_cons_self)
  have live : Pf Δ (named (w.map Fin.succ) 0) 0 := get List.mem_cons_self
  have t : Pf Δ (.mem z.succ w.names.succ) (2^142) :=
    mappedName (Γ:=Δ) (G:=G.succ) (F:=F.succ) (y:=0) (z:=z.succ) (data.map i)
      (Graph.carryPair i pair) (unions.map i) g' k' ih' e live
  exact t.impI.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl

private theorem strengthen (ih : Pf Γ (previous G N z) 0)
    (q : Pf Γ (cleanAt G N z) (2^142+8)) :
    Pf Γ (eval cleanInd (two G N) z) (2^142+122) := by
  have j : Pf Γ (eval (beforeF (box (box cleanTest))) (two G N) z) 0 := ih
  have a := trim (u:=box cleanTest) (of_decide_eq_true rfl) (of_decide_eq_true rfl) j
  have b := trim (u:=cleanTest) (of_decide_eq_true rfl) (of_decide_eq_true rfl) a
  have p : Pf Γ (eval cleanTest (two G N) z) (2^142+8) := q
  exact pad (joinBox (u:=box cleanTest) (of_decide_eq_true rfl)
    (joinBox (u:=cleanTest) (of_decide_eq_true rfl) p b) a)
    (by decide)

private theorem atGround (u : HF.Formula 3) (r : depth u ≤ 80)
    (law : Order.closed n (Foundation.close (inductionF u)) ∈ Γ)
    (step : Pf (eval (beforeF u) (two G.succ N.succ) 0 :: Γ.map (rename Fin.succ))
      (eval u (two G.succ N.succ) 0) (2^142+122)) (z : Fin n) :
    Pf Γ (eval u (two G N) z) (2^142+131) := by
  have p : Pf Γ (rename (two G N) (progressiveF u)) (2^142+128) := by
    rw [progressiveF,rename,rename,SetArithmetic.two_map]
    apply step.impI.allI.enlarge _ le_rfl
    simp only [price,depth,evalDepth,beforeF,depth_rename,K]
    omega
  have h := Foundation.reopenAt (p:=inductionF u) (two G N)
    (by rw [Line.Ground.depth_induction]; omega) law
  rw [inductionF,rename] at h
  exact (ap h p).specialise z (by rw [price,depth]; unfold K; omega)

set_option maxHeartbeats 220000 in
theorem allClean (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (k : Pf Γ (back F w.carrier) 0)
    (ind : Order.closed n cleanAx ∈ Γ) (z : Fin n) :
    Pf Γ (cleanAt G w.names z) (2^142+179) := by
  let P := previous G.succ w.names.succ 0
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have s : Pf Δ P 0 := get List.mem_cons_self
  have g' : Pf Δ (graph .name G.succ M.succ F.succ) 0 := carryGraph i g
  have k' : Pf Δ (back F.succ w.carrier.succ) 0 := carry i k
  have t := atEndpoint (G:=G.succ) (F:=F.succ) (z:=0) (data.map i)
    (Graph.carryPair i pair) (unions.map i) g' k' s
  have u := strengthen (G:=G.succ) (N:=w.names.succ) (z:=0) s t
  have lo : depth cleanTest ≤ 40 := by decide
  have md := Foundation.Chain.boxDepth cleanTest
  have hi := Foundation.Chain.boxDepth (box cleanTest)
  have a : Pf Γ (eval cleanInd (two G w.names) z) (2^142+131) :=
    atGround (G:=G) (N:=w.names) cleanInd (by unfold cleanInd; omega) ind u z
  have b := (splitBox (u:=box cleanTest) (by omega) a).1
  exact (splitBox (u:=cleanTest) (by omega) b).1

private theorem useClean (h : Pf Γ (cleanAt G N z) (2^142+179))
    (s : Pf Γ (symmetric G) 0) (m : Pf Γ (entry G y z) 0) (v : Pf Γ (.mem y N) 0) :
    Pf Γ (.mem z N) (2^142+183) := by
  have a : Pf Γ (reverseAt G y) 2 := (s.allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have b := reverseUse a m
  have t := Hit.mk h (of_decide_eq_true rfl)
  exact (((t.atSlot y).ap b).ap v).pf

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- The single carrier cut leaves the name induction below the budget
for preservation of the domain of names. -/
theorem keepsNames (data : FamilySite.Data Γ w W κ L b M)
    (pair : Order.pairLaw n ∈ Γ) (unions : Unions Γ)
    (g : Pf Γ (graph .name G M F) 0) (sg : Pf Γ (symmetric G) 0)
    (sf : Pf Γ (symmetric F) 0)
    (a : Carrier.Action Γ b F) (o : Order.Frame Γ b w.carrier w.order)
    (c : Pf Γ (graph .condition F M S) 0) (ind : Order.closed n cleanAx ∈ Γ) :
    Keeps Γ G w.names := by
  have law := backLaw data.high a c o sf
  intro m Δ f i y z r v
  let P := back (f F) (f w.carrier)
  have l : Pf Δ P (30*T+516) := carry i law
  have j := comp i (plusHyp Δ P)
  have ax := i _ ind
  rw [Order.closed, Line.rename_comp, show f ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
    funext (fun l => l.elim0)] at ax
  have q := allClean (data.map j) (Graph.carryPair j pair) (unions.map j)
    (carryGraph j g) (get List.mem_cons_self) (.tail _ ax) z
  have t := useClean q (carry j sg) (extra P r) (extra P v)
  exact pad (cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl) t) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mapped
end
