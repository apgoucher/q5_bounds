import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignTransfer
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken

/-! # Applying the binder comparison after a choice of universe element

At the generalisation site the old free arity is in slot 3. Slot 2
contains the old formula code and slot 0 the body under the new binder.
Take depth zero in the comparison table, then install the assignment
selected for the actual stack extension.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get pad extra carry fit room ap bind)
open HistoryAgreement.Graph (Ground)
open DecoderLookup (orderedDepth)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
    {f : Fin n → Fin m} {p q : HF.Formula n} {R : HF.Formula (n+2)} {formula : Bool}
    {U D a b c i j r s x y u v L T w z N t l h : Fin n}

open Propositional (law)
open MP (sat satMap satDepth)
open Rejection.Term (tripleMap)
open MP.Witness.Reach (Base)
open Recognize (site)
open Generalization (parsed packet)
open Row.Rejection (decoderGround liveAssignment lookupBase)
open private Generalization.toRow
  from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize
open private Weaken.same
  from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryWeaken

def Reindex (Γ : List (HF.Formula n)) (U T N x : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → Base Δ → Ground Δ (f U) →
    Pf Δ (rename (two (f U) (f T)) Line.termsF) 8192 → Pf Δ (number (f N)) 512 →
    ∀ h t z, Pf Δ (.mem h (f U)) 0 → Pf Δ (.mem (f x) (f U)) 8192 →
    Pf Δ (.mem t (f U)) 8192 → Pf Δ (ordered h (f x) t) 0 → Pf Δ (empty z) 0 →
    Pf Δ (assigns (f U) (f T) (f N) z t) (2^239)

def AtZero (Γ : List (HF.Formula n)) (U T D N a b : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ z, Pf Δ (number z) 0 → Pf Δ (empty z) 0 →
    Pf Δ (compare true (f U) (f T) (f D) (f N) z (f a) (f b)) (2^239)

theorem aligned {V : Fin n} (A : Base Γ) (G : Ground Γ U)
    (eq : Pf Γ (.eq V U) 145) (nx : Pf Γ (number N) 512)
    (live : Pf Γ (.mem x U) 8192) (terms : Pf Γ (rename (two U T) Line.termsF) 8192)
    (new : Reindex Γ U T N x) (rows : AtZero Γ U T D N a b) :
    Aligned Γ U D V a b x := by
  intro m Δ f e h t head pair lt
  have z := (DecoderArithmetic.Values.zero (A.map e).facts.data).enlarge
    (show AddSeed.K ≤ Strong.K by decide) le_rfl
  let P := andF (number (0 : Fin (m+1))) (empty 0)
  let R := reassign (f U) (f D) (f V) (f a) (f b) t
  let Ξ := P :: Δ.map (rename Fin.succ)
  have s : Pf Ξ P 0 := get List.mem_cons_self
  have k := Force.comp e (bind Δ P)
  let H := empty (0 : Fin (m+1))
  let C := number (0 : Fin (m+1))
  have j := Force.comp k (Force.comp (Force.addContext Ξ C) (Force.addContext (C :: Ξ) H))
  have l := Force.comp (bind Δ P) (Force.comp (Force.addContext Ξ C) (Force.addContext (C :: Ξ) H))
  have ez : Pf (H::C::Ξ) H 0 := get List.mem_cons_self
  have hcomp := rows j 0 (get (.tail _ List.mem_cons_self)) ez
  have u := carry j terms
  rw [Line.rename_comp,SetArithmetic.two_map] at u
  have w := new j (A.map j) (G.map j) u (carry j nx) h.succ t.succ 0 (carry l head)
    (carry j live) (carry l lt) (carry l pair) ez
  have r := atDepthZero (G.map j).site.eq (carry j eq) ez (carry l lt) hcomp w
  have v : Pf Ξ (rename Fin.succ R) (2^239+10048) := by
    rw [show R = reassign (f U) (f D) (f V) (f a) (f b) t from rfl,reassignMap]
    exact (r.inlineProof (extra C (s.right (of_decide_eq_true rfl)))).inlineProof
      (s.left (of_decide_eq_true rfl))
  exact pad (z.exE (p:=P) (q:=R) v (of_decide_eq_true rfl)
    (room ((reassignSize ..).trans (by decide)))) (by decide)

variable {ρ : Fin 23 → Fin n}
theorem fromParsed (e : Force.extend ρ parsed Γ)
    (new : Reindex Γ (ρ (packet (site 2))) (ρ (packet (site 4))) (ρ 3) (ρ (packet 9)))
    (rows : AtZero Γ (ρ (packet (site 2))) (ρ (packet (site 4))) (ρ (packet (site 3)))
      (ρ 3) (ρ 2) (ρ 0)) :
    Aligned Γ (ρ (packet (site 2))) (ρ (packet (site 3))) (ρ (packet 8)) (ρ 2) (ρ 0)
      (ρ (packet 9)) := by
  let i := MP.Witness.into Generalization.hypotheses (Generalization.loc 10)
  have u : Force.extend (ρ ∘ packet) Rejection.seeded Γ :=
    Force.comp (Force.comp Generalization.toRow i) e
  have w := (MP.Witness.parts (MP.Witness.fork (initial 2) 4) 1).1
  have k := Force.addContext (opened (initial 2) 4) (atAll Generalization.loc 0)
  have size := carry (Force.comp k (Force.comp i e)) w
  intro m Δ f ext
  exact aligned (lookupBase.map u) (decoderGround.map u) (carry u Weaken.same)
    (pad size (by decide)) (carry u liveAssignment) (Rejection.Probe.Logic.Refl.terms u) new rows ext

theorem checked
    (new : Reindex parsed (packet (site 2)) (packet (site 4)) 3 (packet 9))
    (rows : AtZero parsed (packet (site 2)) (packet (site 4)) (packet (site 3)) 3 2 0) :
    Generalization.Checked :=
  fromParsed (Force.sameContext parsed) new rows

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment
