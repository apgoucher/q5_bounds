import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # Removing an existential block over an arbitrary list of parameters -/
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def telescope (n : Nat) : (m : Nat) → HF.Formula (n+m) → HF.Formula n
  | 0, u => u
  | m+1, u => telescope n m (ex u)

def shiftSlots (n m : Nat) (i : Fin n) : Fin (n+m) :=
  ⟨i.val + m, Nat.add_lt_add_right i.isLt m⟩

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {u : HF.Formula (n+m)} {v : HF.Formula n}

theorem telescopeDepth (n m : Nat) (u : HF.Formula (n+m)) :
    depth (telescope n m u) = depth u + m*3 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [telescope,ih,depth_ex]; omega

private theorem nextLift (m : Nat) (v : HF.Formula n) :
    rename Fin.succ (rename (shiftSlots n m) v) = rename (shiftSlots n (m+1)) v :=
  CodeInduction.Line.rename_comp _ _ _

private theorem liftZero : rename (shiftSlots n 0) = id := by
  funext v
  exact renameId v

private theorem step {p : HF.Formula (n+(m+1))}
    (body : Deriv (p :: Γ.map (rename (shiftSlots n (m+1))))
      (rename (shiftSlots n (m+1)) v) k e)
    (hp : price (ex p)+64 ≤ k) (hv : price v+64 ≤ k) :
    Deriv (ex p :: Γ.map (rename (shiftSlots n m)))
      (rename (shiftSlots n m) v) k (e+48) := by
  have a : Deriv (ex p :: Γ.map (rename (shiftSlots n m))) (ex p) k 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have b : Deriv (p :: (ex p :: Γ.map (rename (shiftSlots n m))).map (rename Fin.succ))
      (rename Fin.succ (rename (shiftSlots n m) v)) k e := by
    rw [nextLift,List.map_cons,List.map_map,
      show rename Fin.succ ∘ rename (shiftSlots n m) = rename (shiftSlots n (m+1))
        from funext (nextLift m)]
    apply body.weaken
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ ht)
  exact (a.exE b hp (by rwa [price,depth_rename])).enlarge le_rfl (by omega)

/-- Open all m witnesses once, shifting the n original parameters by m.
The price of the enclosing block covers every elimination. -/
theorem openBlock (h : Deriv Γ (telescope n m u) k d)
    (body : Deriv (u :: Γ.map (rename (shiftSlots n m))) (rename (shiftSlots n m) v) k e)
    (hp : price (telescope n m u)+64 ≤ k) (hv : price v+64 ≤ k) :
    Deriv Γ v k (max d (e+m*48)+3) := by
  induction m generalizing e with
  | zero =>
    rw [liftZero,List.map_id,id_eq] at body
    rw [telescope] at hp h
    apply (h.cut body).enlarge
    · simp only [price,depth] at hp hv ⊢
      omega
    · omega
  | succ m ih =>
    rw [telescope] at hp h
    have sm : price (ex u)+64 ≤ k := by
      rw [price,telescopeDepth] at hp
      unfold price
      omega
    exact (ih h (step body sm hv) hp).enlarge le_rfl (by omega)

end Q5Bounds.Frontend.SetProof.Prepared
