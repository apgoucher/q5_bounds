import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachAddressBase

/-! # The payload of a nonzero-tagged line precedes the line

The predecessor of the tag belongs to the left operand of the inner
pair. This makes the right operand strictly smaller than the pair.
The outer pair bounds this intermediate value weakly. -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get extra pad ap)
open Values (carry bind room fit num succMap)
open GraphKit (depth depth_ex depth_and)
open SetArithmetic (rename)
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {t h k v i z b r x y : Fin n}

private theorem fromGraphs (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (tag : Pf Γ (.eq x k) 24) (value : Pf Γ (.eq y v) 48)
    (a : Pf Γ (pairF x y b) 48) (c : Pf Γ (pairF h b r) 48)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^225+2000) := by
  have E := A.facts.data.basis.env
  have w := AddAdvance.selfMember E (pad hk (by decide))
  have g := ap (E.mem (E.refl i) (E.symm (E.trans tag eq))) w
  let P := number t
  let Q := HF.Formula.mem i x
  have j := Force.comp (Force.addContext Γ P) (Force.addContext (P :: Γ) Q)
  have l := MP.Strict.fromGraphs (i:=i) (A.facts.map j) (get (.tail _ List.mem_cons_self))
    (extra Q (extra P out)) (extra Q (extra P value)) (get List.mem_cons_self)
    (extra Q (extra P a)) (extra Q (extra P c))
  exact pad ((l.inlineProof (extra P g)).inlineProof nt) (by decide)

private def inside (k v b : Fin n) :=
  ex (ex (andF (.eq 1 k.succ.succ) (andF (.eq 0 v.succ.succ) (pairF 1 0 b.succ.succ))))

private def outside (h k v r : Fin n) :=
  ex (ex (andF (.eq 1 h.succ.succ)
    (andF (inside k.succ.succ v.succ.succ 0) (pairF 1 0 r.succ.succ))))

private theorem insideSmaller (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (a : Pf Γ (inside k v b) 48) (c : Pf Γ (pairF h b r) 48)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^226) := by
  have sm : depth (inside k v b) ≤ 2000 := by
    simp only [inside,depth_ex,depth_and,Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold inside at a sm
  refine pad (openTwo (T:=.mem v t) (e:=2^225+2000) a sm (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ j tag value pair
  have l := carry j c
  rw [Line.rename_pair] at l
  have o : Pf Δ (.eq r.succ.succ t.succ.succ) 24 := carry j out
  have k' : Pf Δ (.eq k.succ.succ z.succ.succ) 0 := carry j eq
  rw [rename]
  exact fromGraphs (A.map j) (num j nt) o tag value pair l (succMap j hk) k'

private theorem outsideSmaller (A : Base Γ) (nt : Pf Γ (number t) 512)
    (out : Pf Γ (.eq r t) 24) (a : Pf Γ (outside h k v r) 24)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^226+100) := by
  have sm : depth (outside h k v r) ≤ 2000 := by
    simp only [outside,inside,depth_ex,depth_and,Commutative.pairDepth,depth]
    exact of_decide_eq_true rfl
  unfold outside at a sm
  refine pad (openTwo (T:=.mem v t) (e:=2^226) a sm (of_decide_eq_true rfl) ?_) (by decide)
  intro Δ j _ insidePair pair
  have o : Pf Δ (.eq r.succ.succ t.succ.succ) 24 := carry j out
  have k' : Pf Δ (.eq k.succ.succ z.succ.succ) 0 := carry j eq
  rw [rename]
  exact insideSmaller (A.map j) (num j nt) o insidePair pair (succMap j hk) k'

theorem smallerEq (A : Base Γ) (nt : Pf Γ (number t) 512) (_nv : Pf Γ (number v) 512)
    (s : Pf Γ (Recognize.shape t h k v) 0)
    (hk : Pf Γ (successor i z) 0) (eq : Pf Γ (.eq k z) 0) :
    Pf Γ (.mem v t) (2^227) := by
  let P := andF (.eq 0 t.succ) (outside h.succ k.succ v.succ 0)
  have sm : depth (ex P) ≤ 800 := Recognize.shapeDepth t h k v
  have b : price P ≤ AddSeed.K := by rw [depth_ex] at sm; exact fit (by omega)
  have g : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
  have j := bind Γ P
  refine pad (s.exE (p:=P) (q:=.mem v t) (e:=2^226+100) ?_
    (room (sm.trans (by decide))) (of_decide_eq_true rfl)) (by decide)
  rw [rename]
  exact outsideSmaller (h:=h.succ) (r:=0) (A.map j) (num j nt)
    (g.left b) (g.right b) (succMap j hk) (carry j eq)

end Q5Bounds.Frontend.SetProof.Row.Unary
end
