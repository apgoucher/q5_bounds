import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastFixed
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericLeastPositive

/-! # Constructing the emission set at a supplied decoder site

The operator and the intersection can be separated by different
registered tests. No hypothesis about a pre-existing closed set is
needed. Both sets chosen in the construction are live in the actual
universe of the site.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra test part law row)
open Source.Forcing.Decoder (four four_map)
open Superhuge (subset)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U N H X Y i a b : Fin n} {O : HF.Formula 5}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)}
  {σ : Fin 4 → Fin n} {Q : HF.Formula n}

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

theorem openSet (h : Tag.Supplied Γ G s Λ) (sz : depth O ≤ 2^244)
    (ln : Pf Γ (.mem N (s 2)) 0) (w : Pf Γ (Strong.subset O N σ) e)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ X, Pf Δ (.mem X (f (s 2))) 0 → Pf Δ (law O (f N) X (f ∘ σ)) 0 →
        Pf Δ (rename f Q) d) : Pf Γ Q (max (max d e) 9000+100) := by
  let t := law O N.succ 0 (Fin.succ ∘ σ)
  let p := HF.Formula.mem 0 (s 2).succ
  have j := Strong.bind Γ t
  have r : Pf (t :: Γ.map (rename Fin.succ)) t 0 := get List.mem_cons_self
  have l := Row.Unary.Lookup.subsetLive (h.ground.map j)
    (pad (carry j ln) (by decide)) (smaller sz r)
  have k : Force.extend Fin.succ Γ (p::t::Γ.map (rename Fin.succ)) :=
    fun _ i => .tail _ (j _ i)
  have z := go k 0 (get List.mem_cons_self) (extra p r)
  have v : Pf (t :: Γ.map (rename Fin.succ)) (rename Fin.succ Q) (max (d+2) 9000+1) := by
    apply (l.cut z).enlarge _ le_rfl
    simp only [price,K,depth,depth_rename]
    omega
  apply (w.exE (p:=t) (q:=Q) v ?_ ?_).enlarge le_rfl (by omega)
  · change price (Strong.subset O N σ) + 64 ≤ K
    rw [price,setDepth]
    unfold K; omega
  · unfold price K; omega

theorem withLeast (h : Tag.Supplied Γ G s Λ) (sz : depth O ≤ 2^243)
    (mono : Monotone Γ O (s 2) a b) (ln : Pf Γ (.mem N (s 2)) 0)
    (meet : Pf Γ (Strong.subset (family O) N (four N (s 2) a b)) e)
    (image : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Pf Δ (.mem H (f (s 2))) 0 →
        Pf Δ (Strong.subset O (f N) (four H (f (s 2)) (f a) (f b))) e)
    (sm : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ H, Fixed Δ O (f N) (f (s 2)) (f a) (f b) H → Pf Δ (rename f Q) d) :
    Pf Γ Q (max (max d e) (2^236)+4000) := by
  refine pad (openSet (d:=max (max d e) (2^236)+3300) h
    (by rw [familyDepth]; omega) ln meet sm ?_) (by omega)
  intro m Δ f jf H lh t
  rw [four_map] at t
  refine pad (openSet (d:=max d (2^236)+3100) (h.map jf) (sz.trans (by decide))
    (carry jf ln) (image jf H lh) (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g jg X lx u
  rw [four_map] at u
  rw [Line.rename_comp]
  have first := carry jg t
  rw [Strong.renameLaw,four_map] at first
  have k := Force.comp jf jg
  let A := law O (g (f N)) (g H) (four (g H) (g (f (s 2))) (g (f a)) (g (f b)))
  have v : Pf Θ A (2^236+3000) := coincide sz (mono.map k) first lx u
  have z := go (Force.comp k (Force.addContext Θ A)) (g H)
    ⟨sz, extra A (carry jg lh), extra A first, get List.mem_cons_self⟩
  apply (v.cut z).enlarge _ (by omega)
  simp only [price,K,A,depth,lawDepth,depth_rename]
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Least
end

