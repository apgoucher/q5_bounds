import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailFollow

/-! # The search test from a path and the lifted arithmetic facts

D is the code in register 3, and w is the residue stored by the raw
path. Keeping them distinct allows the change of encoding D = S(w). -/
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

def Recover (Γ : List (HF.Formula n)) (L Z X l D M w : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i, Small Δ (g L) i 0 →
    Pf Δ (mark (g L) (g Z) (g X) (g l) (g D) (g M) i) 0 →
    Pf Δ (DecoderArithmetic.Path.point i (g l) (g M) (g w)) d

def Descent (Γ : List (HF.Formula n)) (p : P) (L Z X l D M w : Fin n) (d : Nat) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → ∀ i y, Small Δ (g L) i 0 →
    Pf Δ (number y) 0 → Pf Δ (MP.Witness.link i y) 0 →
    Pf Δ (DecoderArithmetic.Path.point y (g l) (g M) (g w)) 0 →
    Pf Δ (turn p (g L) (g Z) (g X) (g l) (g D) (g M) i) d

/-- Read a bounded flag, use the path at that very row, and hand the
link and the new mark to the child test in a common scope. -/
theorem other (E : Order.EqEnv Γ) (a : Local p)
    (path : Pf Γ (MP.Witness.Reach.step t l M w) 96)
    (read : Recover Γ L Z X l D M w d) (next : Descent Γ p L Z X l D M w e) :
    Other Γ p L Z X l D M t (d+e+1000) := by
  intro m Δ g j i h flag neq
  have a₁ := read j i h flag
  have a₂ := Strong.carry j path
  rw [MP.Witness.Reach.stepMap] at a₂
  let u := DecoderArithmetic.Path.point i (g l) (g M) (g w)
  let Q := turn p (g L) (g Z) (g X) (g l) (g D) (g M) i
  have b := turnDepth a (g L) (g Z) (g X) (g l) (g D) (g M) i
  have ans : Pf (u :: Δ) Q (e+1000) := by
    refine nativeNext ((E.map j).push u) (extra u a₂) (pad (extra u h.num) (by decide))
      (get List.mem_cons_self) (extra u neq) ?_ ?_
    · unfold Q price K
      omega
    intro k Θ f r y n l w
    rw [turnMap]
    have x := next (Force.comp (Force.comp j (Force.addContext Δ u)) r) (f i) y
    exact x (h.map (Force.comp (Force.addContext Δ u) r)) n l w
  exact pad (ans.inlineProof a₁) (by omega)

/-- Instantiate the search with the same bound for the root, the path
parameters and all fields of the terminal line. Numerical and logical
facts all belong to the open context. -/
theorem test (E : Order.EqEnv Γ) (a : Local p)
    (nz : Pf Γ (number Z) d) (nl : Pf Γ (number L) d)
    (sl : Small Γ L l d) (sd : Small Γ L D d) (sm : Small Γ L M d)
    (sr : Small Γ L r d) (sb : Small Γ L b₀ d)
    (pair : Pf Γ (origin pairTest L Z X l D M r b₀) d)
    (hit : Pf Γ (origin (flag 5) L Z X l D M r b₀) d)
    (sh : Small Γ L h d) (sk : Small Γ L k d) (sv : Small Γ L v d)
    (tree : Pf Γ (Probe.bad treeTest L Z X l D M i h k v) d)
    (bad : Pf Γ (Probe.bad p L Z X l D M i h k v) d)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (read : Recover Γ L Z X l D M w d) (next : Descent Γ p L Z X l D M w d) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2*d+2^57) := by
  have z : Follow Γ p L Z X l D M (max (d+217) (d+d+1000)+2^56) := follow E a (terminal sh sk sv tree bad) (other E a path read next)
  exact pad (run nz nl sl sd sm sr sb pair hit z a.price) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
