import Q5Bounds.Q5.Lower.Frontend.CodeCheckRankTag

/-! # Closure of a chosen level under check tags and their adjunction -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckRank
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Force (Pf K N ap get pad carry comp)
open Q5Bounds.Frontend.SetProof.Order Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b r s h t x y z u v : Fin n}

/-- Moving the short rank calculation under a proof of a premise
    increases the larger height by at most three. -/
private theorem bind {P : HF.Formula n} (h : Pf Γ P d) (s : depth P ≤ 430)
    (t : Pf (P :: Γ) (.mem z L) e) : Pf Γ (.mem z L) (max d e+3) := by
  apply (h.cut t).enlarge _ (by omega)
  simp only [price,depth,K]
  omega

private theorem closeAt (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) (q : Target Γ y t z) :
    Pf Γ (.mem z L) (max d (2^120)+208) := by
  let D := Graph.tag y t :: HF.Formula.mem y L :: level κ L :: regularF κ :: Γ
  have i : Force.extend id Γ D :=
    Atoms.EqLogic.keep fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  have a : Frame D κ L :=
    ⟨k.map i,get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self))⟩
  have g : Pf D (.mem z L) (2^120+192) := a.close (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (q.map i)
  have b := bind (extra _ (extra _ (extra _ p))) (of_decide_eq_true rfl) g
  have c := bind (extra _ (extra _ mem)) (of_decide_eq_true rfl) b
  have h := bind (extra _ lev) (small (levelDepth ..)) c
  exact pad (bind reg (small (regDepth ..)) h) (by omega)

/-- Every empty set belongs to L. Nonemptiness of κ comes from regularity. -/
theorem emptyIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (e : Pf Γ (empty y) d) :
    Pf Γ (.mem y L) (max d (2^120)+1280) := by
  let D := empty y :: level κ L :: regularF κ :: Γ
  have a : Frame D κ L :=
    ⟨((k.push _).push _).push _,get (.tail _ (.tail _ List.mem_cons_self)),
      get (.tail _ List.mem_cons_self)⟩
  have g : Pf D (.mem y L) (2^100+176) := a.emptyMember (get List.mem_cons_self)
  have b := bind (extra _ (extra _ e)) (of_decide_eq_true rfl) g
  have c := bind (extra _ lev) (small (levelDepth ..)) b
  exact pad (bind reg (small (regDepth ..)) c) (by omega)

/-- If y lies in L, so does each tagged copy of y. -/
theorem tagIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) : Pf Γ (.mem t L) (max d (2^120)+1280) :=
  pad (closeAt k reg lev mem p (Or.inl rfl)) (by omega)

/-- The check name in the successor construction stays in the same level. -/
theorem adjoinIn (k : Ground Γ) (reg : Pf Γ (regularF κ) d)
    (lev : Pf Γ (level κ L) d) (mem : Pf Γ (.mem y L) d)
    (p : Pf Γ (Graph.tag y t) d) (aj : Pf Γ (Graph.adjoin y t z) d) :
    Pf Γ (.mem z L) (max d (2^120)+1280) := by
  let A := Graph.adjoin y t z
  have q : Target (A :: Γ) y t z := Or.inr (get List.mem_cons_self)
  have h := closeAt (k.push A) (extra A reg) (extra A lev) (extra A mem) (extra A p) q
  exact pad (bind aj (of_decide_eq_true rfl) h) (by omega)

end Q5Bounds.Frontend.SetProof.Decide.CheckRank
end
