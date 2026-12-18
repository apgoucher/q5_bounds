import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryExtraCells
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Turning a scanner guard into a bound on the computed coordinate -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P E)
open MatrixEval.Table (row plus)
open MatrixEval.Coding (pair)
open MP.Witness.Reach (Base)
open Trail (Stage Fits)
open Calc (Tree avoids)
open Strong (Pf pad)
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {B : SortContext sig} {n m j k d e : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R a b x y z : Fin n}
  {α β γ : E} {p q : P}
  {u : Nat} {Δ : List (HF.Formula u)} {g : Fin n → Fin u}

def guardAt (α : E) (p : P) := P.imp (.lt α (.var 14)) p

theorem ExtraFrame.guard (F : ExtraFrame Γ t f L R a b x y)
    (value : Compute Γ t f α k e) (hk : k ≤ 3) (ha : avoids 11 α)
    (run : ∀ {v : Nat} {Δ : List (HF.Formula v)} {g : Fin n → Fin v},
      Force.extend g Γ Δ → ∀ z, Tree Δ t.slots (g ∘ f) t.reg α z 3 →
      Pf Δ (.mem z (g R)) (2^231) → Field Δ t (g ∘ f) (g R) α z →
      Fits Δ (t.view (g ∘ f) p) d) :
    Fits Γ (t.view f (guardAt α p)) (d+e+20) := by
  let H := t.view f (.lt α (.var 14))
  let Q := t.view f p
  let N := Q.imp .bot
  change Fits Γ (H.imp Q) _
  intro size
  rw [depth] at size
  have ih := Force.addContext Γ H
  have a := Force.addContext (H::Γ) N
  have i := Force.comp ih a
  have no : Pf (N::H::Γ) .bot (d+2+e) := by
    refine value i (F.base.map i) ?_
    intro v Δ g j z tree
    have whole : Force.extend g Γ Δ := Force.comp i j
    have h := Strong.carry j (Strong.get (Γ:=N::H::Γ) (p:=H) (d:=0)
      (.tail _ List.mem_cons_self))
    have nq := Strong.carry j (Strong.get (Γ:=N::H::Γ) (p:=N) (d:=0) List.mem_cons_self)
    unfold N Q Stage.view at nq
    unfold H Stage.view at h
    rw [rename,rename,Line.rename_comp] at nq
    rw [Line.rename_comp] at h
    have hs : depth (t.view (g ∘ f) (.lt α (.var 14))) ≤ 2^245 := by
      unfold H Stage.view at size
      rw [depth_rename] at size
      rw [Stage.view,depth_rename]
      omega
    have qs : depth (t.view (g ∘ f) p) ≤ 2^245 := by
      have l : depth Q ≤ 2^245 := by omega
      unfold Q Stage.view at l
      rw [depth_rename] at l
      rw [Stage.view,depth_rename]
      exact l
    have tr : Tree Δ t.slots (g ∘ f) t.reg α z 3 := tree.raise hk
    have lt := Tree.readLess (t:=t) (F.base.map whole) tr (F.radius.map whole) h hs
    exact pad (Strong.ap nq (run whole z tr lt ⟨tr, pad lt (by decide), ha⟩ qs)) (by omega)
  apply no.impI.classical.impI.enlarge _ (by omega)
  simp only [price,Strong.K,N,depth]
  omega

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.One.Counter
end
