import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofWrite

/-! # Where a row of the numeric union came from

Only numeric members need to be classified. Opening the entry gives
the numerical address and the four graphs witnessing its contents.
Either branch reuses this very address.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open GraphKit (depth)
open Strong (Pf K get pad ap extra)
open Row.Rejection.Trail (done)
open private Line.rename_or from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d e k : Nat} {Γ : List (HF.Formula n)} {W A B x a b : Fin n}

theorem splitEntry (hk : k ≤ 1)
    (split : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ i, AddSeed.Pf Δ (number i) 0 → Pf Δ (.mem i (f W)) 0 →
        Pf Δ (orF (.mem i (f A)) (.mem i (f B))) d)
    (src : Pf Γ (entryF k W x a b) e) :
    Pf Γ (orF (entryF k A x a b) (entryF k B x a b)) (e+d+3400) := by
  have size : ∀ {m} (A B x a b : Fin m),
      depth (orF (entryF k A x a b) (entryF k B x a b)) ≤ 2000 := by
    intro m A B x a b
    have l := entrySize hk A x a b
    have r := entrySize hk B x a b
    change depth (.imp (.imp (entryF k A x a b) .bot) (entryF k B x a b)) ≤ _
    simp only [depth]
    omega
  refine pad (withEntry (d:=d+400) hk src (size ..) ?_) (by omega)
  intro m Δ f j i h r w ni hit row
  rw [Line.rename_or,entryMap,entryMap]
  let N := (entryF k (f A) (f x) (f a) (f b)).imp .bot
  let M := HF.Formula.mem i (f A)
  have no : Pf (N::Δ) N 0 := get List.mem_cons_self
  have left := entered hk (row.map (Force.comp (Force.addContext Δ N) (Force.addContext _ M)))
    (get (p:=M) (d:=0) List.mem_cons_self)
  have deny : Pf (N::Δ) (M.imp .bot) 171 :=
    (ap (extra M no) left).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have right := ap (extra N (split j i ni hit)) deny
  have recovered := entered hk (row.map (Force.addContext Δ N)) right
  exact pad ((done recovered).imp ((size ..).trans (by decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
