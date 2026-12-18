import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignRelation

/-! # A common comparison table for generalisation and strengthening -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth iffF)
open Source.Forcing.Arithmetic.Test (tagged)
open Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  Line.rename_pair Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {i T N a z x U D b s t : Fin n}
    {head formula : Bool}

def headSlot (head : Bool) (T s t z : Fin n) : HF.Formula n :=
  if head then oldHead T s t z else .imp .bot .bot

def matchingAt (head : Bool) (U T N z s t : Fin n) :=
  andF (.mem s U) (andF (.mem t U) (andF (oldFree T s t N)
    (andF (oldBound T s t z) (headSlot head T s t z))))

def matchingTwo (head : Bool) (U T N z : Fin n) :=
  matchingAt head U.succ.succ T.succ.succ N.succ.succ z.succ.succ 1 0

def matching (head formula : Bool) (U T D N z a b : Fin n) :=
  row formula U T D a b (matchingTwo head U T N z)

theorem matchingTrue : matching true formula U T D N z a b = compare formula U T D N z a b := rfl

theorem matchingSize (head : Bool) (U T N z s t : Fin n) :
    depth (matchingAt head U T N z s t) ≤ 850 := by
  cases head
  · have q := matchSize U T N z s t
    simp only [matchAt,matchingAt,headSlot,Bool.false_eq_true,↓reduceIte,depth_and,depth] at q ⊢
    omega
  exact matchSize ..

theorem headSlotMap (f : Fin n → Fin m) :
    rename f (headSlot head T s t z) = headSlot head (f T) (f s) (f t) (f z) := by
  cases head
  · rfl
  exact headMap f

theorem matchingAtMap (f : Fin n → Fin m) :
    rename f (matchingAt head U T N z s t) =
      matchingAt head (f U) (f T) (f N) (f z) (f s) (f t) := by
  simp only [matchingAt,Line.rename_and,rename,freeMap,boundMap,headSlotMap]

theorem matchingMap (f : Fin n → Fin m) :
    rename f (matching head formula U T D N z a b) =
      matching head formula (f U) (f T) (f D) (f N) (f z) (f a) (f b) := by
  rw [matching,row,rename,rename,rename,matchingTwo,matchingAtMap,answerMap]
  rfl

theorem matchingUse (h : Pf Γ (matching head formula U T D N z a b) d)
    (u : Pf Γ (matchingAt head U T N z s t) e) :
    Pf Γ (answer formula U T D a b s t) (max d e+10) := by
  apply rowUse (s:=s) (t:=t) h ((matchingSize ..).trans (by decide))
  rw [matchingTwo,matchingAtMap]
  exact u

theorem matchingIntro (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ s t,
    Pf Δ (matchingAt head (f U) (f T) (f N) (f z) s t) 0 →
    Pf Δ (answer formula (f U) (f T) (f D) (f a) (f b) s t) d) :
    Pf Γ (matching head formula U T D N z a b) (d+10) := by
  let R := matchingTwo head U T N z
  let H := Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ H := fun _ h => List.mem_map_of_mem h
  have j := Force.comp i (Strong.bind H R)
  have p := body j 1 0 (get List.mem_cons_self)
  have size := rowSize formula U T D a b (R:=R) ((matchingSize ..).trans (by decide))
  have q := p.impI.allI.allI
  apply q.enlarge _ le_rfl
  simp only [price,max_le_iff]
  simp only [row,depth] at size
  simp only [depth,R,matchingTwo,Function.comp_apply] at size ⊢
  unfold Strong.K
  omega

theorem matchingParts (h : Pf Γ (matchingAt head U T N z s t) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (oldFree T s t N) 72 ∧
    Pf Γ (oldBound T s t z) 96 ∧ Pf Γ (headSlot head T s t z) 96 := by
  have q := matchingSize head U T N z s t
  simp only [matchingAt,depth_and] at q
  unfold matchingAt at h
  have i := h.right (fit (by rw [depth_and,depth_and,depth_and,depth_and]; omega))
  have j := i.right (fit (by rw [depth_and,depth_and,depth_and]; omega))
  have k := j.right (fit (by rw [depth_and,depth_and]; omega))
  exact ⟨h.left (fit (by rw [depth_and,depth_and,depth_and,depth_and]; omega)),
    i.left (fit (by rw [depth_and,depth_and,depth_and]; omega)),
    j.left (fit (by rw [depth_and,depth_and]; omega)),
    k.left (fit (by rw [depth_and]; omega)),k.right (fit (by rw [depth_and]; omega))⟩

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
end
