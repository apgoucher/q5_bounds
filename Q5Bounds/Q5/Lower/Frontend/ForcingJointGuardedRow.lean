import Q5Bounds.Q5.Lower.Frontend.ForcingJointGuardedRowRank
import Q5Bounds.Q5.Lower.Frontend.CodeTotalRowBuild

/-! # Constructing a row with a strengthened guard

First install the union and its level certificate. Form the three
ordered pairs in that context. The row is in the larger regular level
even though the two guards need only belong to the smaller level.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (inLevelF dep_in regularF coordinateF stepF cutF dep_step dep_con)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Choice.SetForcing.Term (unionF rowF consistentF)
open Q5Bounds.Frontend.SetProof.Decide
open Atoms.Equation (join Unions makeSet)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z t a b c w s u v r g p i τ δ T V : Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open private Joint.regularRow from Q5Bounds.Q5.Lower.Frontend.ForcingJointRank
open Greatest.Permutation.Total (assembleRow)

private theorem witness {P : HF.Formula (n+1)}
    (h : Pf Γ (ex P) d) (s : depth (ex P) ≤ 430) (sq : depth Q ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Ξ →
      Pf Ξ P 0 → Pf Ξ (rename Fin.succ Q) e) : Pf Γ Q (max d e+48) :=
  (Hit.mk h s).elim (done (body (added P Γ) (get List.mem_cons_self))) sq

private theorem put {P : HF.Formula n}
    (h : Pf Γ P d) (s : depth P ≤ 430) (sq : depth Q ≤ 430)
    (body : ∀ {Ξ : List (HF.Formula n)}, Force.extend id Γ Ξ → Pf Ξ P 0 → Pf Ξ Q e) :
    Pf Γ Q (max d e+3) :=
  cutHere h s sq (body (push Γ P) (get List.mem_cons_self))

theorem withUnion (laws : Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ)
    (un : Unions Γ) (reg : Pf Γ (regularF τ) 24)
    (na : Pf Γ (inLevelF a τ) 0) (np : Pf Γ (inLevelF p τ) 0)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (unionF (f a) (f p) b) 0 →
      Pf Δ (inLevelF b (f τ)) 0 → Pf Δ (rename f Q) d) :
    Pf Γ Q (d+2^120) := by
  apply pad (d:=max 4 (max 2 (max 300 (max (2^112) d+3)+3)+48)+48) _ (by omega)
  refine witness (makeSet pair a p) (of_decide_eq_true rfl) sz ?_
  intro Ξ i dbl
  have sz₁ := (depth_rename Fin.succ Q).le.trans sz
  refine witness ((un.map i).give 0) (of_decide_eq_true rfl) sz₁ ?_
  intro Θ j h
  let f := Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have u : Force.extend f Γ Θ := Force.comp i j
  have E := (laws.map u).ground.equality
  have c : Pf Θ (doubleton (f a) (f p) 1) 0 := carry j dbl
  have cv : Pf Θ (cover (f a) (f p) 0) 256 :=
    pad (Ordinals.coverJoin E c h) (by decide)
  have l := Ordinals.subJoin (E.leftMem (pad c (by decide))) h
  have r := Ordinals.subJoin (E.rightMem (pad c (by decide))) h
  have reg' := carry u reg
  rw [renReg] at reg'
  have rank := inside (laws.map u) reg' (Rank.carryIn u na) (Rank.carryIn u np) cv
  rw [Line.rename_comp]
  have q : depth (rename f Q) ≤ 430 := (depth_rename f Q).le.trans sz
  refine put (joined cv l r) (of_decide_eq_true rfl) q ?_
  intro Λ k join
  refine put (Rank.carryIn k rank) (small (dep_in ..)) q ?_
  intro Ψ l loc
  have link := Force.comp u (Force.comp k l)
  have j' : Pf Ψ (unionF (f a) (f p) 0) 0 := carry l join
  have out := body link 0 j' loc
  exact out

private theorem withRow (pair : pairLaw n ∈ Γ) (τ i x b : Fin n)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ w, Pf Δ (rowF w (f τ) (f i) (f x) (f b)) 0 →
      Pf Δ (rename f Q) d) : Pf Γ Q (d+600) := by
  apply pad (d:=max 228 (max 228 (max 228 (max 96 d+3)+48)+48)+48) _ (by omega)
  refine witness (makePairs pair τ i) (of_decide_eq_true rfl) sz ?_
  intro Ξ j l
  have sz₁ := (depth_rename Fin.succ Q).le.trans sz
  refine witness (makePairs (Decide.Graph.carryPair j pair) x.succ b.succ)
    (of_decide_eq_true rfl) sz₁ ?_
  intro Θ k r
  have sz₂ := (depth_rename Fin.succ _).le.trans sz₁
  refine witness (makePairs (Decide.Graph.carryPair (Force.comp j k) pair) 1 0)
    (of_decide_eq_true rfl) sz₂ ?_
  intro Λ h w
  let f := Fin.succ ∘ Fin.succ ∘ (Fin.succ : Fin n → Fin (n+1))
  have g : Force.extend f Γ Λ := Force.comp (Force.comp j k) h
  have c : Pf Λ (ordered (f τ) (f i) 2) 24 :=
    pad (carry (Force.comp k h) l) (by decide)
  have a : Pf Λ (ordered (f x) (f b) 1) 24 := pad (carry h r) (by decide)
  have y : Pf Λ (ordered 2 1 0) 24 := pad w (by decide)
  rw [Line.rename_comp,Line.rename_comp]
  refine put (assembleRow c a y) (of_decide_eq_true rfl)
    ((depth_rename f Q).le.trans sz) ?_
  intro Ψ u row
  have link := Force.comp g u
  have out := body link 0 row
  exact out

theorem withGuardedRow (laws : Ordinals.Inputs Γ) (pair : pairLaw n ∈ Γ) (un : Unions Γ)
    (K : CheckRank.Frame Γ τ T) (W : CheckRank.Frame Γ δ V)
    (lt : Pf Γ (.mem τ δ) 0) (ix : Pf Γ (.mem i τ) 0)
    (nx : Pf Γ (inLevelF x τ) 0) (na : Pf Γ (inLevelF a τ) 0)
    (np : Pf Γ (inLevelF p τ) 0) (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ b w, Pf Δ (unionF (g a) (g p) b) 0 →
      Pf Δ (inLevelF b (g τ)) 0 → Pf Δ (rowF w (g τ) (g i) (g x) b) 0 →
      Pf Δ (.mem w (g V)) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d + 2^180) := by
  apply pad (d:=d+2^150+600+2^120) _ (by omega)
  refine withUnion (d:=d+2^150+600) laws pair un K.reg na np sz ?_
  intro m Δ f j b joined member
  refine withRow (d:=d+2^150) (Decide.Graph.carryPair j pair) (f τ) (f i) (f x) b
    ((depth_rename f Q).le.trans sz) ?_
  intro l Ξ g h w row
  have u := Force.comp j h
  have t := W.map u
  have lt' := carry u lt
  have ix' := carry u ix
  have nx' := Rank.carryIn u nx
  have na' := Rank.carryIn h member
  have bound := Joint.regularRow t lt'
    (w:=w) (j:=g (f i)) (y:=g (f x)) (a:=g b) ⟨row,of_decide_eq_true rfl⟩
    ix' nx' na'
  have mem := memOfIn (t.ground.uniformAt (ordOfReg t.reg)) t.lev bound
  rw [Line.rename_comp]
  apply pad (d:=max (2^148+130) d+3) _ (by omega)
  refine put mem (of_decide_eq_true rfl) ((depth_rename (g ∘ f) Q).le.trans sz) ?_
  intro Ψ a' live
  have o : Pf Ξ (unionF (g (f a)) (g (f p)) (g b)) 0 := carry h joined
  have link := Force.comp u a'
  have nb := Rank.carryIn a' na'
  have joined' : Pf Ψ (unionF (g (f a)) (g (f p)) (g b)) 0 := carry a' o
  have row' : Pf Ψ (rowF w (g (f τ)) (g (f i)) (g (f x)) (g b)) 0 := carry a' row
  have out := body link (g b) w joined' nb row' live
  exact out

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.GuardRow
end
