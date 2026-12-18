import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericAdjoinInput

/-! # Adjoining one justified address to a finite accepted table

The premise for the extra row is relative to the old table. No
assumption of acceptance is made about the singleton itself.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open Strong (Pf K pad get)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {A B C : Fin n} {Q : HF.Formula n}
    {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}

open Search.Reflection.Operation.Forward.Joint (adjoinF)
open DecoderArithmetic.Values (num)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
private theorem acceptanceDepth : depth (combined Rest.rest) ≤ 1000 :=
  combinedSize (Rest.small.trans (by decide))

attribute [local irreducible] combined Rest.rest

theorem attach (u : Union Γ A B C)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Supports Γ B A d) :
    Pf Γ (accepts (combined Rest.rest) C) (d+400000) := by
  have away (i : Fin 1) (h : i ≠ 0) : False := h (Subsingleton.elim ..)
  have out := attachSeventeen (fun _ => A) (fun _ => B) (fun _ => C)
    (fun i h => (away i h).elim) (fun i h => (away i h).elim)
    u r (acceptanceDepth.trans (by decide)) l
  exact pad out (by have := acceptanceDepth; omega)

theorem withSupport (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (fa : Pf Γ (finite A) d) (fb : Pf Γ (finite B) d)
    (l : Pf Γ (accepts (combined Rest.rest) A) d)
    (r : Supports Γ B A d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 1000) := by
  refine pad (withFiniteUnion (e:=max (d+400000) e + 10) h paid fa fb sz ?_) (by omega)
  intro m Δ f j W u ft
  have l' := Strong.carry j l
  have r' := r.map j
  rw [renameAccepts] at l'
  let law := accepts (combined Rest.rest) W
  have a := Force.addContext Δ law
  have out := go (Force.comp j a) W (u.map a) (Strong.extra law ft) (get List.mem_cons_self)
  apply ((attach u l' r').cut out).enlarge
  · have sm : depth law ≤ 1000 := by unfold law accepts; rw [depth_rename]; exact acceptanceDepth
    change _ ≤ K
    unfold law at sm
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

variable {i W : Fin n} {k : Nat}

/-- The continuation receives the same old addresses, the new address,
and the finite and accepted laws of the extended table, all in one context. -/
theorem withAdjoin (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (add : adjoinF ∈ Λ) (ni : AddSeed.Pf Γ (number i) 0)
    (fw : Pf Γ (finite W) d) (ok : Pf Γ (accepts (combined Rest.rest) W) d)
    (justified : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ S, SingleRow Δ S (f i) → Supports Δ S (f W) k)
    (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ V, Included Δ (f W) V 200 → Pf Δ (.mem (f i) V) 0 → Pf Δ (finite V) 0 →
      Pf Δ (accepts (combined Rest.rest) V) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (max d k) e + 2^227) := by
  let b := max (max d k) 1327
  refine pad (withSingle (d:=max (b+2^225) (e+500) + 1000)
    h.basis (h.laws _ add) i sz ?_) (by unfold b; omega)
  intro m Δ f j S row
  have f₀ := Strong.carry j fw
  have a₀ := Strong.carry j ok
  rw [renameFinite] at f₀
  rw [renameAccepts] at a₀
  have ss := row.bounded (h.basis.map j) (num j ni)
  refine withSupport (d:=b) (e:=e+500) (h.map j) paid
    (pad f₀ (by unfold b;omega)) (pad ss (by unfold b;omega))
    (pad a₀ (by unfold b;omega)) ((justified j S row).pad (by unfold b;omega))
    (by rw [depth_rename];exact sz) ?_
  intro m' Θ g l V u fv valid
  rw [Line.rename_comp]
  let N := HF.Formula.mem (g (f i)) (g S)
  have t := Force.addContext Θ N
  have joined := Force.comp j l
  have ni' := num joined ni
  have here := u.right.use t (g (f i)) (AddSeed.extra N ni') (get List.mem_cons_self)
  have hit : Pf Θ (.mem (g (f i)) V) 227 :=
    here.inlineProof ((row.map l).enter (h.basis.map joined))
  let H := HF.Formula.mem (g (f i)) V
  let w := Force.addContext Θ H
  have out := go (Force.comp joined w) V (u.left.map w) (get List.mem_cons_self)
    (Strong.extra H fv) (Strong.extra H valid)
  exact pad (out.inlineProof hit) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
