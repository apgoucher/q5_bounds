import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # Rewriting under guards and quantifiers

The base rank k is unchanged. Each direction needs room for the
implication between the two endpoints, even at an identity leaf. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GuardRewrite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex depth_rename)
open SetArithmetic (rename)

variable {n k d e : Nat} {Γ Δ : List (HF.Formula n)}
    {a b p q r s : HF.Formula n} {u v : HF.Formula (n+1)}

abbrev lift (Γ : List (HF.Formula n)) := Γ.map (rename Fin.succ)

def rank (k : Nat) (p q : HF.Formula n) := max k (price (.imp p q))

def neg (p : HF.Formula n) := p.imp .bot

structure Bi (Γ : List (HF.Formula n)) (p q : HF.Formula n) (k d : Nat) : Prop where
  forward : Deriv Γ (.imp p q) (rank k p q) d
  backward : Deriv Γ (.imp q p) (rank k p q) d

theorem rank_comm (k : Nat) (p q : HF.Formula n) : rank k p q = rank k q p := by
  simp only [rank,price,depth,max_comm]

theorem Bi.ofProofs (x : Deriv Γ (.imp p q) k d) (y : Deriv Γ (.imp q p) k d) :
    Bi Γ p q k d :=
  ⟨x.enlarge (le_max_left ..) le_rfl,y.enlarge (le_max_left ..) le_rfl⟩

theorem Bi.symm (x : Bi Γ p q k d) : Bi Γ q p k d :=
  ⟨x.backward.enlarge (rank_comm k p q).le le_rfl,
   x.forward.enlarge (rank_comm k p q).le le_rfl⟩

theorem Bi.refl (p : HF.Formula n) : Bi Γ p p k 2 := by
  have t : Deriv (p :: Γ) p k 0 := (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact ⟨t.impI,t.impI⟩

theorem Bi.pad (x : Bi Γ p q k d) (a : d ≤ e) : Bi Γ p q k e :=
  ⟨x.forward.enlarge le_rfl a,x.backward.enlarge le_rfl a⟩

theorem Bi.weaken (x : Bi Γ p q k d) (i : ∀ t ∈ Γ, t ∈ Δ) : Bi Δ p q k d :=
  ⟨x.forward.weaken i,x.backward.weaken i⟩

theorem Bi.push (x : Bi Γ p q k d) (a : HF.Formula n) : Bi (a :: Γ) p q k d :=
  x.weaken fun _ i => .tail _ i

theorem Bi.use (x : Bi Γ p q k d) (h : Deriv Γ p k e) (s : price (.imp p q) ≤ k) :
    Deriv Γ q k (max d e + 1) :=
  (x.forward.mp h).enlarge (max_le (max_le le_rfl s) le_rfl) le_rfl

private theorem implication (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Deriv Γ (.imp (.imp p r) (.imp q s)) (rank k (.imp p r) (.imp q s)) (max d e + 7) := by
  let t := HF.Formula.imp p r
  have f : Deriv (q :: t :: Γ) t 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (q :: t :: Γ) q 0 0 := .hyp List.mem_cons_self
  have a := f.mp (((x.push t).push q).backward.mp h)
  apply (((y.push t).push q).forward.mp a).impI.impI.enlarge
  · simp only [t,rank,price,depth]
    omega
  · omega

theorem Bi.imp (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (.imp p r) (.imp q s) k (max d e + 7) :=
  ⟨implication x y,(implication x.symm y.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem negate (x : Bi Γ p q k d) :
    Deriv Γ (.imp (neg p) (neg q)) (rank k (neg p) (neg q)) (d+6) := by
  have f : Deriv (q :: neg p :: Γ) (neg p) 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (q :: neg p :: Γ) q 0 0 := .hyp List.mem_cons_self
  apply (f.mp (((x.push (neg p)).push q).backward.mp h)).impI.impI.enlarge
  · simp only [neg,rank,price,depth]
    omega
  · omega

theorem Bi.not (x : Bi Γ p q k d) : Bi Γ (neg p) (neg q) k (d+6) :=
  ⟨negate x,(negate x.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem guarded (x : Bi (a :: Γ) p q k d) :
    Deriv Γ (.imp (.imp a p) (.imp a q)) (rank k (.imp a p) (.imp a q)) (d+6) := by
  let t := HF.Formula.imp a p
  have f : Deriv (a :: t :: Γ) t 0 0 := .hyp (.tail _ List.mem_cons_self)
  have h : Deriv (a :: t :: Γ) a 0 0 := .hyp List.mem_cons_self
  have y : Bi (a :: t :: Γ) p q k d := by
    apply x.weaken
    intro u i
    rcases List.mem_cons.mp i with rfl | i
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ i)
  apply (y.forward.mp (f.mp h)).impI.impI.enlarge
  · simp only [t,rank,price,depth]
    omega
  · omega

theorem Bi.guard (x : Bi (a :: Γ) p q k d) :
    Bi Γ (.imp a p) (.imp a q) k (d+6) :=
  ⟨guarded x,(guarded x.symm).enlarge (rank_comm ..).le le_rfl⟩

private theorem quantify (x : Bi (lift Γ) u v k d) :
    Deriv Γ (.imp (.all u) (.all v)) (rank k (.all u) (.all v)) (d+9) := by
  have f : Deriv (.all u :: Γ) (.all u) 0 0 := .hyp List.mem_cons_self
  have y := x.push (rename Fin.succ (.all u))
  apply ((y.forward.mp f.fresh).allI (Δ:=.all u :: Γ)).impI.enlarge
  · simp only [rank,price,depth]
    omega
  · omega

theorem Bi.all (x : Bi (lift Γ) u v k d) : Bi Γ (.all u) (.all v) k (d+9) :=
  ⟨quantify x,(quantify x.symm).enlarge (rank_comm ..).le le_rfl⟩

theorem Bi.ex (x : Bi (lift Γ) u v k d) :
    Bi Γ (VonNeumannArithmetic.ex u) (VonNeumannArithmetic.ex v) k (d+21) :=
  x.not.all.not

theorem Bi.and (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (andF p r) (andF q s) k (max d e + 19) :=
  (x.imp y.not).not.pad (by omega)

theorem Bi.or (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (orF p r) (orF q s) k (max d e + 13) :=
  (x.not.imp y).pad (by omega)

theorem Bi.guardAnd (x : Bi (a :: Γ) p q k d) :
    Bi Γ (andF a p) (andF a q) k (d+18) :=
  x.not.guard.not

theorem Bi.iff (x : Bi Γ p q k d) (y : Bi Γ r s k e) :
    Bi Γ (andF (.imp p r) (.imp r p)) (andF (.imp q s) (.imp s q)) k (max d e + 26) :=
  ((x.imp y).and (y.imp x)).pad (by omega)

end Q5Bounds.Frontend.SetProof.GuardRewrite
end
