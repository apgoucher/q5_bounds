import Q5Bounds.Q5.Lower.Frontend.CodeRowTableBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowTableReadGuard

/-! # Reading a table index guard before replaying its consequent -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction
open MatrixEval (P)
open Trail (Stage Fits)
open Calc (Tree)
open Strong (Pf pad ap extra get)
open GraphKit (depth)
variable {B : SortContext sig} {n m d : Nat} {Γ : List (HF.Formula n)}
  {t : Stage B m} {f : Fin m → Fin n} {L R i z : Fin n} {q : P}

/-- Keep the arithmetic index proof as a hypothesis in the body, then
discharge it by applying the body to the decoded comparison. -/
theorem Surface.index (src : Surface Γ t f L R z) (p : Tree Γ t.slots f t.reg (.var 16) i 3)
    (run : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → Pf Δ (.mem i z) 0 →
      Fits Δ (t.view f q) d) :
    Fits Γ (t.view f (.imp (.lt (.var 16) (.var 15)) q)) (max d (2^231)+24) := by
  obtain ⟨_,_,_,_,_,_,_,out,_⟩ := src.data
  let r := t.view f (.lt (.var 16) (.var 15))
  let e := Force.addContext Γ r
  let a := HF.Formula.mem i z
  have body := run (Force.addContext Γ a) (get List.mem_cons_self)
  intro sm
  change depth (.imp r (t.view f q)) ≤ _ at sm
  have h := sm
  rw [depth] at h
  have low : Pf (r::Γ) a (2^231) :=
    Tree.readLess (t:=t) (f:=f) (out.A.map e) (p.map e) (src.pos.map e)
      (get List.mem_cons_self) (by change depth r ≤ _; omega)
  have act := body.imp (by rw [depth]; unfold a; rw [depth]; omega)
  exact (ap (extra r act) low).impI.enlarge (max_le le_rfl
    (by unfold price Strong.K; omega)) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special.Counter
end
