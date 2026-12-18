import Q5Bounds.Q5.Lower.Frontend.CodeRowExchangeInduction
import Q5Bounds.Q5.Lower.Frontend.CodeSearchRowFacts

/-! # Shared proof rows after both addition inductions

The old theory is extended by the two Separation instances used
for left-successor addition and for interchange. Both have ground
deductions. Their translations at the progress site are exposed
together with the other eight Separation tests.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Input
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction DecoderArithmetic
open GraphKit (depth depth_rename)
open Search.Reflection Search.Reflection.Operation
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {Ξ : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

def exchangeTheory (n : Nat) :=
  Order.closed n (Values.sep (Unpair.Interchange.point 1 0)) ::
  Order.closed n (Values.sep (Unpair.LeftProof.addPoint 1 0)) :: combined n

theorem exchangeDepth (n : Nat) : ∀ p ∈ exchangeTheory n, depth p ≤ 2^246 := by
  intro p h
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  rcases List.mem_cons.mp h with rfl | h
  · rw [Order.closed,depth_rename]
    decide +kernel
  exact combinedDepth n p h

theorem exchange (i : ∀ p ∈ exchangeTheory 5, p ∈ Ξ) :
    Unpair.LeftProof.Exchange (augmented Ξ) := by
  have j : ∀ p ∈ combined 5, p ∈ Ξ := fun p h => i p (.tail _ (.tail _ h))
  have a : ∀ p ∈ arithmetic 5, p ∈ Ξ :=
    fun p h => j p (.tail _ (.tail _ (.tail _ h)))
  obtain ⟨_,_,A,_⟩ := rowData a
  have c : Unpair.LeftProof.Compare (augmented Ξ) :=
    .tail _ (j _ (.tail _ List.mem_cons_self))
  have l : Unpair.LeftProof.AddInd (augmented Ξ) :=
    .tail _ (i _ (.tail _ List.mem_cons_self))
  have e : Unpair.Interchange.Ind (augmented Ξ) := .tail _ (i _ List.mem_cons_self)
  intro m Δ f k x b y z t u v w sx sy p q r
  exact Unpair.Interchange.derive A c l e k sx sy p q r

theorem fromArithmeticLaws (i : ∀ p ∈ exchangeTheory 5, p ∈ Ξ)
    (r : Remaining Ξ) : Shared Ξ :=
  fromExchange (fun p h => i p (.tail _ (.tail _ h))) (exchange i) r

theorem atExchange (r : Remaining (exchangeTheory 5)) : Shared (exchangeTheory 5) :=
  fromArithmeticLaws (fun _ h => h) r

def exchangeSeparations : List (HF.Formula 0) :=
  Values.sep (Unpair.Interchange.point 1 0) ::
  Values.sep (Unpair.LeftProof.addPoint 1 0) :: separations

def ExchangeSeparated (Ω : List (HF.Formula 1)) : Prop :=
  ∀ q ∈ exchangeSeparations, Force.Pf (contextAt Ω)
    (Force.tr Force.progressSite 0 Fin.elim0 q) (2^253)

theorem forcedExchange (h : Forward.Fixed (site Ω) Force.progressSite)
    (s : ExchangeSeparated Ω) : ∀ u ∈ exchangeTheory 5, Force.Pf (contextAt Ω)
      (Force.tr Force.progressSite 0 Force.progressSlots u) (2^253) := by
  have a {q : HF.Formula 0} (j : q ∈ exchangeSeparations) :
      Force.Pf (contextAt Ω) (Force.tr Force.progressSite 0 Force.progressSlots
        (Order.closed 5 q)) (2^253) := by
    rw [Order.closed,Force.trRename,show Force.progressSlots ∘ Fin.elim0 = Fin.elim0 from
      funext fun i => i.elim0]
    exact s q j
  intro u i
  rcases List.mem_cons.mp i with rfl | i
  · exact a List.mem_cons_self
  rcases List.mem_cons.mp i with rfl | i
  · exact a (.tail _ List.mem_cons_self)
  exact forcedCombined h (fun q j => s q (.tail _ (.tail _ j))) u i

end Q5Bounds.Frontend.SetProof.Row.Input
end
