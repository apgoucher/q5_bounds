import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialApp

/-! # Closure of the term comparison rows under the substitution rules -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (tagged)
open Propositional (law)
open Term (tripleMap)
open GraphKit (depth_ex)
open private Line.rename_num Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {A B C L M s z b τ : Fin n} {insert form : Bool}

open MP.Witness.Reach (Base)
open HistoryAgreement.Graph (Ground)

theorem unpack (h : Pf Γ (aligned insert U T x z s t) 0) :
    Pf Γ (.mem s U) 24 ∧ Pf Γ (.mem t U) 48 ∧ Pf Γ (free T s t) 72 ∧
    Pf Γ (bound T s t z) 96 ∧ Pf Γ (hole insert T s t z x) 96 := by
  have a := freeSize T s t
  have b := boundSize T s t z
  have c := holeSize insert T s t z x
  have u := h.right (fit ((alignedSize ..).trans (by decide)))
  have v := u.right (fit (by simp only [depth_and,depth];omega))
  have w := v.right (fit (by simp only [depth_and];omega))
  exact ⟨h.left (fit ((alignedSize ..).trans (by decide))),
    u.left (fit (by simp only [depth_and,depth];omega)),
    v.left (fit (by simp only [depth_and];omega)),
    w.left (fit (by simp only [depth_and];omega)),w.right (fit (by simp only [depth_and];omega))⟩

private theorem tagMap (g : Fin n → Fin m) (j : Nat) :
    rename g (tagged j a i) = tagged j (g a) (g i) := by
  rw [tagged,Line.rename_ex,Line.rename_and,Line.rename_num,Line.rename_pair]
  rfl

theorem atVar {j : Nat} (hj : j ≤ 1)
    (h : Pf Γ (variableAt j T s t i) d) (na : Pf Γ (number a) 0)
    (tag : Pf Γ (tagged j a i) 0) : Pf Γ (same T s t a a) (d+4) := by
  have w := (h.allE a).enlarge (max_le le_rfl (fit ((varSize j hj T s t i).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagMap,sameMap] at w
  exact pad (ap (ap w na) tag) (by omega)

theorem atBound (h : Pf Γ (bound T s t z) d) (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (same T s t a a) (d+7) := by
  have w := (h.allE i).enlarge (max_le le_rfl (fit ((boundSize T s t z).trans (by decide)))) le_rfl
  rw [rename,rename,variableMap] at w
  exact pad (atVar (by decide) (ap w lt) na tag) (by omega)

theorem atFree (h : Pf Γ (free T s t) d) (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (same T s t a a) (d+7) := by
  have w := (h.allE i).enlarge (max_le le_rfl (fit ((freeSize T s t).trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,variableMap] at w
  exact pad (atVar (by decide) (ap w ni) na tag) (by omega)

theorem atHole (h : Pf Γ (hole true T s t z x) d)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0) :
    Pf Γ (same T s t a x) (d+4) := by
  have sz := holeSize true T s t z x
  have w := (h.allE a).enlarge (max_le le_rfl (fit (sz.trans (by decide)))) le_rfl
  rw [rename,Line.rename_number,rename,tagMap,sameMap] at w
  exact pad (ap (ap w na) tag) (by omega)

theorem stepBound (lt : Pf Γ (.mem i z) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a i) 0) :
    Pf Γ (row insert false U T D x z a a) 113 := by
  refine rowIntro (d:=103) ?_
  intro m Δ g e s t h
  exact atBound (unpack h).2.2.2.1 (carry e lt) (MP.numMap e na) (MP.Tag.mapTag e tag)

theorem stepFree (ni : Pf Γ (number i) 0)
    (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 1 a i) 0) :
    Pf Γ (row insert false U T D x z a a) 89 := by
  refine rowIntro (d:=79) ?_
  intro m Δ g e s t h
  exact atFree (unpack h).2.2.1 (MP.numMap e ni) (MP.numMap e na) (MP.Tag.mapTag e tag)

theorem stepInsert (na : Pf Γ (number a) 0) (tag : Pf Γ (tagged 0 a z) 0) :
    Pf Γ (row true false U T D x z a x) 110 := by
  refine rowIntro (d:=100) ?_
  intro m Δ g e s t h
  exact atHole (unpack h).2.2.2.2 (MP.numMap e na) (MP.Tag.mapTag e tag)

/-- The source has only one unary function. Its interpretation is the
identity, so each returned output is an output of the child. -/
def Application (Γ : List (HF.Formula n)) (a b : Fin n) : Prop :=
  ∃ r o, Pf Γ (number a) 512 ∧ Pf Γ (number b) 512 ∧ Pf Γ (number r) 512 ∧
    Pf Γ (tagged 2 a r) 0 ∧ Pf Γ (empty o) 0 ∧ Pf Γ (pairF b o r) 0

theorem Application.map (h : Application Γ a b) (e : Force.extend g Γ Δ) :
    Application Δ (g a) (g b) := by
  obtain ⟨r,o,na,nb,nr,tag,zero,eq⟩ := h
  exact ⟨g r,g o,MP.numMap e na,MP.numMap e nb,MP.numMap e nr,MP.Tag.mapTag e tag,
    carry e zero,MP.Tag.mapPair e eq⟩

theorem Application.out (h : Application Γ a b) (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (lu : Pf Γ (tripleF T a s u) 0) :
    Pf Γ (tripleF T b s u) (2^232) := by
  obtain ⟨r,o,na,nb,nr,tag,zero,eq⟩ := h
  exact Term.childTriple A G terms l na nb nr tag zero eq lu

theorem stepApplication (A : Base Γ) (G : Ground Γ U)
    (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (left : Application Γ a i) (right : Application Γ b j)
    (child : Pf Γ (row insert false U T D x z i j) d) :
    Pf Γ (row insert false U T D x z a b) (max d (2^232) + 50) := by
  refine rowIntro (d:=max d (2^232)+40) ?_
  intro m Δ g e s t h
  have c := carry e child
  rw [rowMap] at c
  have w : Pf Δ (same (g T) s t (g i) (g j)) (max d 0+10) := rowUse c h
  refine pad (sameIntro (d:=max d (2^232)+20) ?_) (by omega)
  intro m' Θ g' e' u v pu pv
  obtain ⟨ls,lt,_⟩ := unpack h
  have ee := Force.comp e e'
  have ht := carry ee terms
  rw [Line.rename_comp,SetArithmetic.two_map] at ht
  have tr := carry e' w
  rw [sameMap] at tr
  have lu := (left.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' ls) (by decide)) pu
  have rv := (right.map ee).out (A.map ee) (G.map ee) ht (pad (carry e' lt) (by decide)) pv
  exact pad (sameUse tr lu rv) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
