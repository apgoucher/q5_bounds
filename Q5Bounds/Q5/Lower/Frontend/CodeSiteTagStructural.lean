import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagLeaf
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagQuant

/-! # Reading an open, fixed formula in the decoder

The induction works for every live assignment stack that carries the
free variables in order. In the quantifier case a new stack comes from
the caller, with a new variable in its head. -/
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

def score (q : HF.Formula n) := 2^235 + 10000 + 20000 * depth q

theorem readAtStack (atomic : AtomicStep)
    (B : Supplied Γ G s Λ) (p : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ) (q : HF.Formula k)
    (sm : depth (rel q (s 2) ρ) ≤ 1024) (valid : literal (code q) = true)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (code q) a) :
    Bi Γ (sat (s 2) (s 3) a σ) (rel q (s 2) ρ) K (score (rel q (s 2) ρ)) := by
  induction q generalizing n with
  | bot =>
    rw [code] at read
    cases read with
    | pair nt nz pair label payload =>
      cases label with
      | lit tag =>
        cases payload with
        | lit zero =>
          exact (atFalse B live na nt nz tag pair zero).pad (by unfold score;omega)
  | eq i j =>
    exact (atEquality atomic B p live w i j valid na read).pad (by unfold score;omega)
  | mem i j =>
    exact (atMember atomic B p live w i j valid na read).pad (by unfold score;omega)
  | imp u v ih jh =>
    rw [rel,depth] at sm
    have vu : literal (code u) = true ∧ literal (code v) = true := by
      simpa [code,literal] using valid
    rw [code] at read
    cases read with
    | pair _ _ parent label payload =>
      cases label with
      | lit tag =>
        cases payload with
        | pair nx ny sub l r =>
          have f := ih B live w (by omega) vu.1 nx l
          have g := jh B live w (by omega) vu.2 ny r
          exact (atImp B live na nx ny tag parent sub (by omega) (by omega) f g).pad
            (by unfold score;rw [rel,depth];omega)
  | all u ih =>
    let η : Fin (_+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ ρ)
    let b := rel u (s 2).succ η
    have low : depth b ≤ 1024 := by
      rw [rel,depth,depth] at sm
      unfold b η; omega
    have lit : literal (code u) = true := by simpa [code,literal] using valid
    rw [code] at read
    cases read with
    | @pair t x _ _ _ nt nx pair label r =>
      cases label with
      | lit tag =>
        have result := atAll (p:=b) (d:=score b) B live na nt nx tag pair low (by
          intro Δ g arg ord fresh
          let F := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
          let env := Fin.succ ∘ η
          have stack : Stack Δ (F (s 2)) 0 env := by
            rw [Stack]
            exact ⟨F σ,carry g live,arg,ord,w.map g⟩
          have l : depth (rel u (F (s 2)) env) ≤ 1024 :=
            (depthRel ..).le.trans low
          have a := ih (s:=F ∘ s) (σ:=0) (ρ:=env) (B.map g) fresh stack l lit
            (Row.MP.numMap g nx) (r.map g)
          unfold b
          rw [renameRel]
          have z := depthRel u (F (s 2)) env (s 2).succ η
          exact a.pad (by unfold score;change _ + 20000 * depth (rel u (F (s 2)) env) ≤ _;omega))
        refine result.pad ?_
        unfold score b η
        rw [rel,depth,depth]
        omega

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
