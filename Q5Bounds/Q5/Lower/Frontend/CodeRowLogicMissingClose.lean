import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingTables
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicMissingDeny
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacScanned
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicVacDispatch

/-! # The ordinary and deleted tables both fail the requested lookup

For ordinary substitution a hit would give the comparison denied at the
start of the branch. For vacuity a hit would read back the one deleted
pair. Only closure of the table under the scanner rules is needed.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MP.Witness.Reach (Base)
open SetArithmetic (rename)
open Strong (Pf)
open Source.Forcing.Arithmetic.Test (numeralF)
open Trail (Fits Small)
open MatrixEval.RejectPath

namespace Special.Counter
open Alignment (Directory entry)
variable {n k : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {erase insert form : Bool} {U T D x p₀ p₁ l M v c o r z i y a b : Fin n}

theorem target {L Z j D₀ M₀ h t u w p q : Fin n}
    (A : Base Γ) (dir : Directory Γ erase insert U T D x p₀ p₁ l M v)
    (succ : AddSeed.Pf Γ (successor v c) 0)
    (nm : AddSeed.Pf Γ (number M) 0)
    (no : AddSeed.Pf Γ (number o) 0)
    (lit : AddSeed.Pf Γ (numeralF o k) 0)
    (hk : (if form then 1 else 0) = k)
    (sp : Span Γ r z i y a b)
    (deny : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ →
      Pf Δ (entry erase insert form (g U) (g T) (g D) (g x) (g p₀) (g p₁)
        (g z) (g a) (g b)) (2^232) → Pf Δ .bot (2^232+200)) :
    Fits Γ (stage.view (slots (querySlots f L Z j D₀ M₀ h t o a b p q u w) r l c M)
      (absent k)) priceLimit := by
  subst k
  refine refuteLookup A dir succ nm no lit sp ?_ ?_ ?_ ?_ ?_ deny
  · exact ⟨.there (.there .here),rfl,rfl⟩
  · exact ⟨.there .here,rfl,rfl⟩
  · exact ⟨.here,rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there (.there (.there (.there (.there .here)))))))),rfl,rfl⟩
  · exact ⟨.there (.there (.there (.there (.there (.there (.there (.there .here))))))),rfl,rfl⟩

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 24 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
    {k : Nat} {x z a b r l c M v : Fin n},
    Record Γ k f x z a b r l c M v →
    ∀ L Z l₀ D M₀ h o p q u w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) →
    AddSeed.Pf Γ (number o) 0 → AddSeed.Pf Γ (numeralF o k) 0 →
    Room Γ L (if k = 0 then o else x) o a b p q u w →
    Small Γ L r (2^230) → Small Γ L l (2^230) → Small Γ L c (2^230) → Small Γ L M (2^230) →
    let σ := slots (querySlots f L Z l₀ D M₀ h (if k = 0 then o else x)
      o a b p q u w) r l c M
    test Γ L σ

def Closure : Prop := Need fun Γ _ σ => Fits Γ (stage.view σ Inst.closeCheck) priceLimit

theorem ofClosure (cls : Closure) : Checks := by
  intro n Γ f k x z a b r l c M v data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm
  refine ⟨cls data L Z l₀ D M₀ h o p q u w bounds hd no lit room sr sl sc sm, ?_⟩
  have hk : (if (k == 1) then 1 else 0) = k := by
    have h := data.kind
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> rfl
  obtain ⟨i,j,hsp⟩ := data.span
  refine target (form:=(k == 1)) (lookupBase.map data.scope) (Alignment.Directory.plain data.table a b)
    data.succ data.factor no lit hk hsp ?_
  intro m Δ g e got
  have h := Strong.carry e data.denied
  rw [rename,Alignment.rowMap,rename] at h
  exact Strong.pad (Strong.ap h got) (by decide)

end Special.Counter

namespace Vac
open Special.Counter (Length priceLimit)
open Special (Room querySlots)

def Need (test : ∀ {n : Nat}, List (HF.Formula n) → Fin n → (Fin 24 → Fin n) → Prop) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
      {e i x c r l M v b : Fin n},
    FilterData Γ f e i x c r l M v b → Length Γ r l → Base Γ →
    ∀ L Z l₀ D M₀ h o a b₀ z w,
    Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4) →
    Parts Γ h (f 10) (f 6) → AddSeed.Pf Γ (number o) 0 →
    AddSeed.Pf Γ (numeralF o 1) 0 →
    Room Γ L e o (f 10) (f 10) a b₀ z w →
    Small Γ L r (2^230) → Small Γ L l (2^230) →
    Small Γ L b (2^230) → Small Γ L M (2^230) →
    test Γ L (Special.Counter.slots (querySlots f L Z l₀ D M₀ h e o (f 10) (f 10) a b₀ z w) r l b M)

def Closure : Prop := Need fun Γ _ σ =>
  Fits Γ (Special.Counter.stage.view σ Inst.closeCheck) priceLimit

theorem ofClosure (cls : Closure) : Scan := by
  intro n Γ f e i x c r l M v b data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm
  refine ⟨cls data len A L Z l₀ D M₀ h o a b₀ z w bounds hd no lit room sr sl sc sm, ?_⟩
  refine Special.Counter.target (form:=true) A (Special.Alignment.Directory.filtered data.table data.path)
    data.step data.nm no lit rfl data.span ?_
  intro m Δ g j got
  exact Strong.pad (Special.Alignment.entryDeny (A.map j).eq got) (by decide)

end Vac
end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
