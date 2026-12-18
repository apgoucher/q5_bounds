import Q5Bounds.Q5.Lower.Frontend.CodeSetAssemble

/-! # Mapping a deduction through eleven existential slots

At each level the current witness supplies the corresponding slot of
the target. Existential elimination removes it from the conclusion.
The background retains only the original input slot.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepare
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open GraphKit (depth depth_ex)
open private CodeInduction.Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

abbrev K := 2^256
abbrev H := 2^253

def eleven (p : HF.Formula 12) : HF.Formula 1 :=
  ex (ex (ex (ex (ex (ex (ex (ex (ex (ex (ex p))))))))))

theorem elevenDepth (p : HF.Formula 12) : depth (eleven p) = depth p + 33 := by
  simp only [eleven,depth_ex]

variable {n k d : Nat} {Ω : List (HF.Formula 1)}

private def MapProof (Γ : List (HF.Formula n)) (p q : HF.Formula n) (k d : Nat) :=
  price p + 64 ≤ k → price q + 64 ≤ k → Deriv (p :: Γ) q k d

private theorem closeOne {Γ : List (HF.Formula n)} {p q : HF.Formula (n+1)}
    (a : MapProof (Γ.map (rename Fin.succ)) p q k d) :
    MapProof Γ (ex p) (ex q) k (d+60) := by
  intro hp hq
  have smaller {u : HF.Formula (n+1)} (h : price (ex u) + 64 ≤ k) : price u + 64 ≤ k := by
    rw [price,depth_ex] at h
    unfold price
    omega
  have out := (a (smaller hp) (smaller hq)).exFresh ((Nat.le_add_right _ _).trans hq)
  have body : Deriv (p :: (ex p :: Γ).map (rename Fin.succ)) (rename Fin.succ (ex q))
      k (d+12) := by
    apply out.weaken
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact List.mem_cons_self
    · exact .tail _ (.tail _ hu)
  have hit : Deriv (ex p :: Γ) (ex p) k 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  exact (hit.exE (q:=ex q) body hp hq).enlarge le_rfl (by omega)

private def shift (n : Nat) (Ω : List (HF.Formula 1)) : List (HF.Formula (n+1)) :=
  Ω.map (rename (fun _ => Fin.last n))

private theorem next {p q : HF.Formula (n+2)}
    (a : MapProof (shift (n+1) Ω) p q k d) :
    MapProof (shift n Ω) (ex p) (ex q) k (d+60) := by
  apply closeOne
  have eq : (shift n Ω).map (rename Fin.succ) = shift (n+1) Ω := by
    rw [shift,shift,List.map_map]
    apply congrArg (fun f => Ω.map f)
    funext u
    exact CodeInduction.Line.rename_comp _ _ _
  rw [eq]
  exact a

private theorem same (p : HF.Formula 1) : rename (fun _ : Fin 1 => Fin.last 0) p = p := by
  have e : (fun _ : Fin 1 => Fin.last 0) = id := funext (Fin.cases rfl fun i => i.elim0)
  rw [e]
  suffices ∀ {m} (u : HF.Formula m), rename id u = u from this p
  intro m u
  induction u with
  | all p ih =>
    rw [rename,show (Fin.cases 0 (Fin.succ ∘ id) : Fin (_+1) → Fin (_+1)) = id
      from funext (Fin.cases rfl fun _ => rfl),ih]
  | imp p q a b => exact congrArg₂ _ a b
  | _ => rfl

theorem mapEleven {p q : HF.Formula 12}
    (body : Deriv (p :: raised Ω) q k d)
    (hp : price (eleven p) + 64 ≤ k) (hq : price (eleven q) + 64 ≤ k) :
    Deriv (eleven p :: Ω) (eleven q) k (d+660) := by
  have a : MapProof (shift 11 Ω) p q k d := fun _ _ => body
  have b : MapProof (shift 0 Ω) (eleven p) (eleven q) k (d+660) :=
    next (next (next (next (next (next (next (next (next (next (next a))))))))))
  have e : shift 0 Ω = Ω := by
    unfold shift
    rw [show rename (fun _ : Fin 1 => Fin.last 0) = id from funext same,List.map_id]
  rw [e] at b
  exact b hp hq

end Q5Bounds.Frontend.SetProof.Prepare
end
