import Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion

/-! # A common bound for the eight alternatives of the formula decoder -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth_and)
open Strong (Pf get ap pad extra fit)
open MP (Move)

variable {n d : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}

private theorem cover (a : Move Γ p q d) (bound : d ≤ 2^225 + 10000) :
    Move Γ p q (2^225+10000) := fun i j => pad (a i j) bound

theorem selectMoves {t α β γ δ ε ζ η θ : HF.Formula n} {da db dc dd de df dg dh : Nat}
    (a : Move Γ α q da) (b : Move Γ β q db)
    (c : Move Γ γ q dc) (l : Move Γ δ q dd)
    (i : Move Γ ε q de) (f : Move Γ ζ q df)
    (j : Move Γ η q dg) (k : Move Γ θ q dh)
    (bound : max da (max db (max dc (max dd (max de (max df (max dg dh)))))) ≤ 2^225+10000) :
    Move Γ (andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))) q
      (2^226) := by
  intro u v
  simp only [max_le_iff] at bound
  obtain ⟨ha,hb,hc,hl,hi,hf,hj,hk⟩ := bound
  have h := Move.split (cover a ha) (Move.split (cover b hb) (Move.split (cover c hc)
    (Move.split (cover l hl) (Move.split (cover i hi) (Move.split (cover f hf)
      (Move.split (cover j hj) (cover k hk)))))))
  rw [depth_and] at u
  have z := h (by omega) v
  let w := andF t (orF α (orF β (orF γ (orF δ (orF ε (orF ζ (orF η θ)))))))
  have y : Pf (w :: Γ) w 0 := get List.mem_cons_self
  have x := y.right (fit (by rw [depth_and]; omega))
  exact pad (Recognize.close (by rw [depth_and]; omega) v (ap (extra w z) x)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Gate
end
