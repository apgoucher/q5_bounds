import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTruth
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagStackLookup
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflLaw

/-! # Decoding the two kinds of atomic formulas -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit (depth depth_rename depth_and)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open GuardRewrite (Bi)
open Row.Propositional (law)
open Row.MP (sat satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
open Probe.Logic.Special
open Probe.Logic.Special.Alignment (Atomic)
variable {n k d e : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a b c r t x y z X Y Z W U D σ : Fin n} {Λ : List (HF.Formula 0)}

private theorem indexTag (i : Fin k) (r : Read Γ X Y Z W (index i) a) :
    ∃ b, Pf Γ (tagged 0 a b) 64 := by
  cases r with
  | @pair t b _ _ _ _ _ pair l _ =>
    cases l with
    | lit label => exact ⟨b,pad (Gate.taggedAt (by decide) label pair) (by decide)⟩

def AtomicStep : Prop :=
  ∀ {n op : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1} {s : Fin 6 → Fin n}
    {Λ : List (HF.Formula 0)} {σ a i j k l x y : Fin n},
    Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 → (op = 2 ∨ op = 3) →
    Atomic Γ op a i j → Pf Γ (tagged 0 i k) 64 → Pf Γ (tagged 0 j l) 64 →
    Pf Γ (tripleF (s 4) i σ x) (2^234) → Pf Γ (tripleF (s 4) j σ y) (2^234) →
    Pf Γ (law (sat (s 2) (s 3) a σ) (Alignment.rel op x y)) (2^235)

private theorem leaf {op : Nat} (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (hij : i.val ≤ 31 ∧ j.val ≤ 31)
    (hk : op = 2 ∨ op = 3) (a' : Atomic Γ op a x y)
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (l : Read Γ X Y Z W (index i) x) (r : Read Γ X Y Z W (index j) y) :
    Bi Γ (sat (s 2) (s 3) a σ) (Alignment.rel op (ρ i) (ρ j)) K (2^235+24) := by
  obtain ⟨_,left⟩ := indexTag i l
  obtain ⟨_,right⟩ := indexTag j r
  have eq := atomic B live hk a' left right
    (lookup B p live w i hij.1 nx l) (lookup B p live w j hij.2 ny r)
  exact toBi eq (by rw [satDepth];decide) (by rw [Alignment.relSize];decide)

theorem atEquality (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (good : literal (code (.eq i j)) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code (.eq i j)) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (.eq (ρ i) (ρ j)) K (2^235+24) := by
  have valid : i.val ≤ 31 ∧ j.val ≤ 31 := by simpa [code,literal,index] using good
  rw [code] at read
  cases read with
  | @pair t r _ _ _ _ _ outer l u =>
    cases l with
    | lit tag =>
      cases u with
      | @pair x y _ _ _ nx ny sub f g =>
        have m : Atomic Γ 3 a x y :=
          ⟨pad na (by decide),pad nx (by decide),pad ny (by decide),t,r,y,tag,outer,sub,rfl⟩
        exact leaf atomic B p live w i j valid (.inr rfl) m nx ny f g

theorem atMember (atomic : AtomicStep) (B : Supplied Γ G s Λ)
    (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (good : literal (code (.mem i j)) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code (.mem i j)) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (.mem (ρ i) (ρ j)) K (2^235+24) := by
  have valid : i.val ≤ 31 ∧ j.val ≤ 31 := by simpa [code,literal,index] using good
  rw [code] at read
  cases read with
  | @pair t r _ _ _ _ _ outer l u =>
    cases l with
    | lit tag =>
      cases u with
      | @pair x b _ _ _ nx _ sub f v =>
        cases v with
        | @pair y z _ _ _ ny _ pair g v =>
          cases v with
          | lit zero =>
            have m : Atomic Γ 2 a x y :=
              ⟨pad na (by decide),pad nx (by decide),pad ny (by decide),t,r,b,tag,outer,sub,
                by rw [if_pos rfl]; exact ⟨z,zero,pair⟩⟩
            exact leaf atomic B p live w i j valid (.inl rfl) m nx ny f g

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
