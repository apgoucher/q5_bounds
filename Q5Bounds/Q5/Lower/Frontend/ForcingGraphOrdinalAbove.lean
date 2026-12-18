import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalOmega
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalDown
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLimit
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalGap
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower
import Q5Bounds.Q5.Lower.Frontend.CodeNumberCases
import Q5Bounds.Q5.Lower.Frontend.CodeNumberSetup
import Q5Bounds.Q5.Lower.Frontend.CodeDecideDecoder
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! Comparison with a non-numerical member of κ puts the set of numbers in κ. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad N carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (regularF)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Decide
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s : Fin n} {f : Fin n → Fin m}

private theorem overNumber (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (num : Pf Γ (numbers w) 0) :
    Pf Γ (transitiveFormula w) 1200 := by
  let p := HF.Formula.mem 0 w.succ
  let q := HF.Formula.mem (0 : Fin (n+2)) 1
  let B := p :: Γ.map (rename Fin.succ)
  let A := q :: B.map (rename Fin.succ)
  have lift := added q B
  have j := Force.comp (added p Γ) lift
  have l : Pf A (.mem 1 w.succ.succ) 0 := carry lift (get (u:=p) List.mem_cons_self)
  have b := carryNumbers j (pad num (by decide : 0 ≤ 48))
  have k := ap (testNumber b 1).1 l
  have d := NumberCases.memberNumber (e.map j).equality (S.map j)
    (pad k (by decide)) (b:=0) (get List.mem_cons_self)
  have h := ap (testNumber b 0).2 d
  have a : Goal Γ (transitiveFormula w) 893 := (done h).imp.all.imp.all
  exact pad (a (of_decide_eq_true rfl)) (by decide)

private theorem omegaOrd (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (num : Pf Γ (numbers w) 0)
    (tn : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ x, Pf Δ (number x) 0 → Pf Δ (transitiveFormula x) (2^220)) :
    Pf Γ (ordinalFormula w) (2^221) := by
  let p := HF.Formula.mem 0 w.succ
  let B := p :: Γ.map (rename Fin.succ)
  have j := added p Γ
  have b := carryNumbers j (pad num (by decide : 0 ≤ 48))
  have k := ap (testNumber b 0).1 (get (d:=0) List.mem_cons_self)
  have h := tn (Force.comp j (push B (number 0))) 0 (get List.mem_cons_self)
  have a : Goal Γ (ordinalFormula w) (max 1200 (75+2^220+2+4)+24) :=
    (done (overNumber e S num)).leftRight (done (h.inlineProof k)).imp.all
  exact pad (a (small (ordDepth ..))) (by decide)

private theorem lowerOmega (e : Inputs Γ) (ox : Pf Γ (ordinalFormula x) 512)
    (ow : Pf Γ (ordinalFormula w) 0) (nw : Pf Γ (numbers w) 0)
    (b : Pf Γ (.mem a x) 24) (nb : Pf Γ (N (number a)) (2^112)) :
    Pf Γ (.mem w x) (2^114) := by
  let h := N (HF.Formula.mem w x)
  let p := HF.Formula.mem x w
  have ord := e.compare (pad ow (by decide)) ox
  have k := testNumber (pad nw (by decide)) a
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have v := trans (extra p ow) m (extra p b)
  have deny : Pf Γ (N p) (2^112+3) := (done (ap (extra p nb) (ap (extra p k.1) v))).imp
    (of_decide_eq_true rfl)
  have r := ap (ap (extra h ord) (get (d:=0) List.mem_cons_self)) (extra h deny)
  have E := e.equality.push h
  have y := ap (E.mem (E.refl a) (E.symm r)) (extra h b)
  have u := ap (extra h nb) (ap (extra h k.1) y)
  exact u.impI.classical.enlarge (of_decide_eq_true rfl) (by decide)

private theorem memberFromLimit (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ NumberCases.seed 0)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0)
    (nw : Pf Γ (numbers w) 0) (ow : Pf Γ (ordinalFormula w) 0) :
    Pf Γ (.mem w x) (2^115) := by
  let P := andF (HF.Formula.mem (0 : Fin (n+1)) x.succ) (regularF 0)
  let B := P :: Γ.map (rename Fin.succ)
  have j := added P Γ
  have p : Pf B P 0 := get List.mem_cons_self
  have d : depth P ≤ 210 := by
    have := regDepth (0 : Fin (n+1))
    simp only [P,depth_and,depth]; omega
  have u : price P ≤ K := by unfold K price; omega
  have b : Pf B (.mem 0 x.succ) 24 := p.left u
  have r : Pf B (regularF 0) 24 := p.right u
  have j' := Force.comp j (push B (regularF 0))
  have c := avoid (a:=0) (e.map j') (get List.mem_cons_self) (S.map j') (carry j' h)
  have v := lowerOmega (e.map j') (x:=x.succ) (w:=w.succ)
    (carry j' (isOrdinal o)) (carry j' ow) (carryNumbers j' nw) (extra _ b) c
  exact pad ((lowerReg o).exE (q:=.mem w x) (v.inlineProof r) (by
    change price (ex P) + 64 ≤ K
    rw [price,depth_ex]; unfold K; omega)
    (of_decide_eq_true rfl)) (by decide)

private def omegaBelow (x : Fin n) := ex (andF (.mem 0 x.succ) (numbers 0))

private theorem byNumbers (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ NumberCases.seed 0)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0)
    (nw : Pf Γ (numbers w) 0) (ow : Pf Γ (ordinalFormula w) (2^221)) :
    Pf Γ (omegaBelow x) (2^222) := by
  let p := ordinalFormula w
  have j := push Γ p
  have l := memberFromLimit (e.map j) (S.map j) (extra p h) (extra p o)
    (extra p nw) (get List.mem_cons_self)
  have i := (l.inlineProof ow).andI nw (of_decide_eq_true rfl)
  exact pad (Deriv.exI (p:=andF (.mem 0 x.succ) (numbers 0)) w i (of_decide_eq_true rfl)) (by decide)

theorem above (e : Inputs Γ) (S : NumberCases.Separate Γ)
    (h : Pf Γ (closed n NumberSetup.seed) 0)
    (s : closed n (PathSeparate.sepF (number (0 : Fin 1))) ∈ Γ)
    (t : closed n (PathSeparate.sepF (transitiveFormula (0 : Fin 1))) ∈ Γ)
    (o : Pf Γ (rename (fun _ => x) GraphKit.Orders.both) 0) :
    Pf Γ (rename (fun _ => x) GraphKit.Premise.aboveOmega) (2^223) := by
  let p := numbers (0 : Fin (n+1))
  let B := p :: Γ.map (rename Fin.succ)
  have j := added p Γ
  have a : Pf B p 0 := get List.mem_cons_self
  have tn := omegaOrd (w:=0) (e.map j) (S.map j) a
    (fun k _ m => transNumber ((e.map j).map k) (k _ (j _ t)) (carry (Force.comp j k) h) m)
  have oi := carry j o
  rw [Line.rename_comp] at oi
  have b := byNumbers (w:=0) (x:=x.succ) (e.map j) (S.map j) (carry j h) oi a tn
  change Pf Γ (omegaBelow x) (2^223)
  exact pad ((omegaOf h s).exE (q:=omegaBelow x) b (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Simple
end
