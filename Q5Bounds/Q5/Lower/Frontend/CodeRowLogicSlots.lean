import Q5Bounds.Q5.Lower.Frontend.CodeRowPropConvert
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPHistory
import Q5Bounds.Q5.Lower.Frontend.CodeRowGatePositiveMap

/-! # Placing a decoded propositional circuit in the verifier slots

The ten inherited slots are shared by the two presentations. They
start at position 12 in the circuit and position 7 in the packet.
The root reads the inherited conclusion. For every other occurrence
the canonical layout indexes the list of proper names, so the same
assignment works for all the gate equations at once.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open MatrixEval.RejectPath (Pattern)
open Source.Forcing (Decoder)
open SetArithmetic (rename)
open Propositional (Tree schema schema_code names Layout atCode equations law signed)
open private Propositional.nodes from Q5Bounds.Q5.Lower.Frontend.CodeRowLayout
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m k : Nat}

private def assignSlots (k : Nat) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (i : Fin 22) : Fin n :=
  if h : 12 ≤ i.val then f ⟨i.val-5,by omega⟩ else ρ ((names k)[i.val]?.getD .x)

private theorem inherited (k : Nat) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n) (i : Fin 10) :
    assignSlots k f ρ (Children.up 12 i) = f (Children.up 7 i) := by
  rw [assignSlots,dif_pos (by simp only [Children.up,Fin.val_succ]; omega)]
  apply congrArg f
  apply Fin.ext
  simp only [Children.up,Fin.val_succ]
  omega

private theorem proper {t : Tree} {p : Pattern} (h : p ∈ Propositional.nodes t)
    (ne : p ≠ t.code) : p ∈ (Propositional.nodes t).tail := by
  cases t <;> simp_all [Propositional.nodes]

private theorem atOccurrence (hk : k < 20) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (he : ρ (schema k).code = f 10) (p : Pattern)
    (hp : p ∈ names k ∨ p ∈ Propositional.nodes (schema k)) :
    rename (assignSlots k f ρ) (atCode Layout.canonical k p) =
      MP.sat (f (Recognize.site 2)) (f (Recognize.site 3)) (ρ p) (f 9) := by
  have key : assignSlots k f ρ (Layout.canonical.slot k p) = ρ p := by
    by_cases h : p = Pattern.logical k
    · rw [h,Layout.canonical.root k hk,inherited,← schema_code hk,he]
      rfl
    have occ : p ∈ names k := hp.elim id fun h' =>
      .tail _ (.tail _ (.tail _ (proper h' (by rwa [schema_code hk]))))
    have bound := Layout.freshSlot h
    rw [assignSlots,dif_neg (by omega),Layout.recovers hk occ h]
    rfl
  rw [atCode,Children.answer,Line.rename_comp,Decoder.four_map,MP.satAt]
  simp only [Function.comp_apply,inherited,key]
  rfl

private theorem rewire (σ : Fin m → Fin n) (u : Tree)
    (a : Pattern → HF.Formula m) (b : Pattern → HF.Formula n)
    (hx : rename σ (a .x) = b .x) (hy : rename σ (a .y) = b .y)
    (hz : rename σ (a .z) = b .z)
    (h : ∀ p ∈ Propositional.nodes u, rename σ (a p) = b p) :
    rename σ (a u.code) = b u.code ∧
      rename σ (equations a u) = equations b u := by
  induction u with
  | x => exact ⟨hx,rfl⟩
  | y => exact ⟨hy,rfl⟩
  | z => exact ⟨hz,rfl⟩
  | const v =>
    have w := h _ List.mem_cons_self
    refine ⟨w,?_⟩
    rw [equations,equations]
    unfold signed
    split <;> simp only [rename,w]
  | neg p ih =>
    have w := h _ List.mem_cons_self
    obtain ⟨wp,ep⟩ := ih fun i hi => h i (.tail _ hi)
    refine ⟨w,?_⟩
    simp only [equations,law,Line.rename_and,rename,w,wp,ep]
  | bin op p q ih jh =>
    have w := h _ List.mem_cons_self
    obtain ⟨wp,ep⟩ := ih fun i hi => h i (.tail _ (List.mem_append_left _ hi))
    obtain ⟨wq,eq⟩ := jh fun i hi => h i (.tail _ (List.mem_append_right _ hi))
    refine ⟨w,?_⟩
    simp only [equations,law,Line.rename_and,rename,Gate.combineMap,w,wp,wq,ep,eq]

theorem reslot (hk : k < 20) (f : Fin 17 → Fin n) (ρ : Pattern → Fin n)
    (he : ρ (schema k).code = f 10) :
    ∃ σ : Fin 22 → Fin n, σ ∘ Children.up 12 = f ∘ Children.up 7 ∧
      rename σ (equations (atCode Layout.canonical k) (schema k)) =
        equations (fun p => MP.sat (f (Recognize.site 2)) (f (Recognize.site 3))
          (ρ p) (f 9)) (schema k) := by
  have p := atOccurrence hk f ρ he
  refine ⟨assignSlots k f ρ, funext (inherited k f ρ), ?_⟩
  exact (rewire _ _ _ _ (p .x (.inl List.mem_cons_self))
    (p .y (.inl (.tail _ List.mem_cons_self)))
    (p .z (.inl (.tail _ (.tail _ List.mem_cons_self))))
    (fun t ht => p t (.inr ht))).2

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
