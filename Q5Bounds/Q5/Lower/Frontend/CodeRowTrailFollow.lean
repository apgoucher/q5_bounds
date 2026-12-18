import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRun
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailDepth
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNative

/-! # Following the path at every bounded index

An arbitrary index either agrees with the terminal node or has a
marked child. Transport the entire terminal test in the first case.
The second case uses the successor law of the given path. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {a b : HF.Formula n} {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

theorem turnMap (g : Fin n → Fin m) (p : P) (L Z X l D M i : Fin n) :
    rename g (turn p L Z X l D M i) =
      turn p (g L) (g Z) (g X) (g l) (g D) (g M) (g i) := by
  have e : g ∘ Fin.cases i (table L Z X l D M) =
      Fin.cases (g i) (table (g L) (g Z) (g X) (g l) (g D) (g M)) := by
    rw [← tableMap]
    exact funext (Fin.cases rfl fun _ => rfl)
  rw [turn,Stage.view,Line.rename_comp,e]
  rfl

theorem turnDepth (a : Local p) (L Z X l D M i : Fin n) :
    depth (turn p L Z X l D M i) ≤ 2^50 :=
  a.step (u:=point) ((((Prepared.start.push 2).push 3).push 4).push 5) _

private theorem changeAt (E : Order.EqEnv Γ) {U : HF.Formula (m+1)}
    (u : depth U ≤ 2^50) (eq : Pf Γ (.eq i t) 0)
    (h : Pf Γ (rename (Fin.cases t f) U) d) :
    Pf Γ (rename (Fin.cases i f) U) (d+2^55) := by
  have r : Order.AtRank.Agree Strong.K Γ (Fin.cases t f) (Fin.cases i f) 5 := by
    refine Fin.cases ?_ (fun j => ?_)
    · exact ⟨Order.AtRank.symm (by decide) E eq,pad eq (by decide)⟩
    · have a := Order.AtRank.refl (k:=Strong.K) (by decide) E (f j)
      exact ⟨pad a (by decide),pad a (by decide)⟩
  have k := Order.AtRank.congr E U (by unfold Strong.K; omega) _ _ r (by decide)
  exact pad (ap k h) (by omega)

private theorem split {q : HF.Formula n}
    (u : Pf (HF.Formula.eq i t :: Γ) q d)
    (v : Pf ((HF.Formula.eq i t).imp .bot :: Γ) q e)
    (b : depth q ≤ 2^50) : Pf Γ q (max d e+32) := by
  let p := HF.Formula.eq i t
  let s := q.imp .bot
  have k : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have l := ((extra p k).mp (u.weaken (Θ:=p :: s :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp l)
  apply bad.impI.classical.enlarge
  · simp only [s,p,price,depth,Strong.K]
    omega
  · omega

def Other (Γ : List (HF.Formula n)) (p : P) (L Z X l D M t : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Pf Δ ((HF.Formula.eq i (g t)).imp .bot) 0 →
    Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

theorem follow (E : Order.EqEnv Γ) (a : Local p)
    (endpoint : Fits Γ (turn p L Z X l D M t) d) (tail : Other Γ p L Z X l D M t e) :
    Follow Γ p L Z X l D M (max d e + 2^56) := by
  intro m Δ g j i h q _
  let s := HF.Formula.eq i (g t)
  let u := s.imp .bot
  have k := Force.addContext Δ u
  have neq := tail (Force.comp j k) i (h.map k) (extra u q) (get List.mem_cons_self)
  have eq := Strong.carry j (endpoint ((turnDepth a ..).trans (by decide)))
  rw [turnMap] at eq
  have b := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have c := b
  unfold turn Stage.view at eq c
  rw [depth_rename] at c
  have v := changeAt ((E.map j).push s) c (get (p:=s) List.mem_cons_self) (extra s eq)
  exact pad (split v neq b) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
