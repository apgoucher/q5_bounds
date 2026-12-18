import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagParse
import Q5Bounds.Q5.Lower.Frontend.CodeRowFlagNativeValue

/-! # Transporting the multiplier and quotient registers -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Strong (Pf pad get extra carry)
open SetArithmetic (Slots rename three)
open GraphKit (depth)
open MatrixEval (Arg E)
open MatrixEval.Limited (wks top graph)
open Item1SchemaChallenge (sig)
open Item1IntrinsicQuantified (N)
open MP.Witness.Reach (Base)
open Probe.Calc (test openRegister)
open private Line.rename_prod Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {s : Slots B [] m} {ρ : Nat → Arg B} {f : Fin m → Fin n}
  {x y z a M q D : Fin n} {k : Nat}

namespace Read

abbrev Reg (s : Slots B [] m) (f : Fin m → Fin n) (ρ : Nat → Arg B) (k : Nat) (a : Fin n) :=
  ∃ r : Variable B N, ρ k = .bvar r ∧ f (s.bound r) = a

theorem Reg.push {n' : Nat} (h : Reg s f ρ k a) (g : Fin n → Fin n') (v : Fin n') :
    Reg s.bind (Fin.cases v (g ∘ f)) (wks ρ) k (g a) := by
  obtain ⟨r,hr,ha⟩ := h
  exact ⟨.there r,by rw [wks,hr]; rfl,congrArg g ha⟩

open private Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem changeLeft (A : Base Γ) (reg : Reg s f ρ k a)
    (h : Pf Γ (test s.bind (Fin.cases x f) (graph (wks ρ) top (.var k))) 0)
    (u : Pf Γ (prodF x y z) 0) : Pf Γ (prodF a y z) (2^226) := by
  obtain ⟨r,hr,ha⟩ := reg
  have l := openRegister A k r hr ha h
  have p : Order.AtRank.Agree Strong.K Γ (three x y z) (three a y z) (2^225+5) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0))
    · exact ⟨pad l (by decide),Order.AtRank.symm (by decide) A.eq l⟩
    · have e := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq y
      exact ⟨pad e (by decide),pad e (by decide)⟩
    have e := Order.AtRank.refl (k:=Strong.K) (by decide) A.eq z
    exact ⟨pad e (by decide),pad e (by decide)⟩
  have h := Order.AtRank.congr A.eq (prodF 0 1 2)
    (by rw [Unpair.prodDepth]; decide) _ _ p (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at h
  exact pad (Strong.ap h u) (by decide)

theorem stepMap {m' : Nat} {g : Fin n → Fin m'} {Δ : List (HF.Formula m')}
    (u : Force.extend g Γ Δ) (h : Pf Γ (prodF x y z) 0)
    (w : Pf Γ (successor z D) 0) :
    Pf Δ (prodF (g x) (g y) (g z)) 0 ∧ Pf Δ (successor (g z) (g D)) 0 := by
  have t := carry u h
  rw [Line.rename_prod] at t
  exact ⟨t,carry u w⟩

theorem deny {m' : Nat} {g : Fin n → Fin m'} {Δ : List (HF.Formula m')}
    (u : Force.extend g Γ Δ) (h : Pf Γ ((value a M q D).imp .bot) 0) :
    Pf Δ ((value (g a) (g M) (g q) (g D)).imp .bot) 0 := by
  have t := carry u h
  rw [rename,value,Line.rename_ex,Line.rename_and,resultMap] at t
  exact t

end Read

end Q5Bounds.Frontend.SetProof.Row.Rejection.Flag
end
