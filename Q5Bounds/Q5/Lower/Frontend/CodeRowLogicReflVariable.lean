import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflApply
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermUnique
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermTransfer

/-! # Comparison of all possible outputs of a variable

Passing from equality of lookup relations to the two-output form
requires uniqueness of the second variable's output. All of this
takes place in the same term table.
-/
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
open Unary.Alignment (equalAt)
open GuardRewrite (Bi)

theorem agreeAt {k : Nat} (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (na : Pf Γ (number a) 512) (tag : Pf Γ (tagged k a i) 0) (hk : k ≤ 1)
    (rel : Term.SameLookup Γ s t a a) (lu : Pf Γ (tripleF T a s u) 0)
    (rv : Pf Γ (tripleF T a t v) 0) : Pf Γ (.eq u v) (2^231+48) := by
  have e := Term.transferRaw A G h l r na na tag tag hk hk rel
  have usz : price (equalAt T s t a a) ≤ Strong.K := fit ((Unary.Alignment.equalSize ..).le.trans (by decide))
  have k := (e.allE u).enlarge (max_le le_rfl usz) le_rfl
  rw [rename,tripleMap,tripleMap] at k
  have ru := ap k lu
  let P := tripleF T a t u
  have ext := Force.addContext Γ P
  have w := Term.variableUnique (A.map ext) (G.map ext) (extra P h)
    (extra P r) (extra P na) (extra P tag) hk (get List.mem_cons_self) (extra P rv)
  have p := Recognize.close (p:=P) (by unfold P;rw [GuardRewrite.Lookup.tripleDepth];decide)
    (of_decide_eq_true rfl) w
  exact pad (ap p ru) (by decide)

theorem freeBy (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (l : Pf Γ (.mem s U) 8192) (r : Pf Γ (.mem t U) 8192)
    (rel : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
      ∀ i a, Pf Δ (number i) 0 → Pf Δ (tagged 1 a i) 0 → Term.SameLookup Δ (g s) (g t) a a) :
    Pf Γ (free T s t) (2^231+74) := by
  apply freeIntro (d:=2^231+60)
  intro m Δ g e i a ni na tag
  apply sameIntro (d:=2^231+48)
  intro k Θ j ext u v lu rv
  have ee := Force.comp e ext
  have terms := carry ee h
  rw [Line.rename_comp,SetArithmetic.two_map] at terms
  exact agreeAt (A.map ee) (G.map ee) terms (carry ee l) (carry ee r)
    (pad (MP.numMap ext na) (by decide)) (MP.Tag.mapTag ext tag)
    (by decide) (Term.SameLookup.map (rel e i a ni tag) ext) lu rv

theorem freeSelf (A : Base Γ) (G : Ground Γ U)
    (h : Pf Γ (rename (two U T) Line.termsF) 8192)
    (r : Pf Γ (.mem t U) 8192) : Pf Γ (free T t t) (2^231+74) := by
  refine freeBy A G h r r ?_
  intro m Δ g e i a ni tag k Θ j ext u
  exact (Bi.refl _).pad (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Alignment
end
