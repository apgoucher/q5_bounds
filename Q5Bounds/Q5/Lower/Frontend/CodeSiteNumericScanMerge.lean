import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanChange
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanUnion
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanFinite
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericScanSplit

/-! # Combining the numerical domains and the positive row implications -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_ex depth_and)
open Strong (Pf K pad carry ap get extra fit)
open Row.Rejection.Trail (Fits done)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W A B C x a b : Fin n} {P Q : HF.Formula n}

variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {R : HF.Formula n}

/-- Cut the bound into the context once, even when many subsequent
operations need to appeal to the finiteness of this table. -/
theorem withFiniteUnion (h : Tag.Supplied Γ G s Λ) (paid : RawSeparate.sepF unionTest ∈ Λ)
    (l : Pf Γ (finite A) d) (r : Pf Γ (finite B) d) (sz : depth Q ≤ 2^245)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ W, Union Δ (f A) (f B) W → Pf Δ (finite W) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max (d+2^225) e + 500) := by
  refine pad (withUnion (d:=max (d+2^225) e+300) h paid A B sz ?_) (by omega)
  intro m Δ f j W u
  have l' := carry j l
  have r' := carry j r
  rw [renameFinite] at l' r'
  have b := finiteOfSplit (h.basis.map j) (d:=200) u.split l' r'
  have i := Force.addContext Δ (finite W)
  have a := go (Force.comp j i) W (u.map i) (get List.mem_cons_self)
  apply (b.cut a).enlarge
  · have small : depth (finite W) ≤ 4000 := of_decide_eq_true rfl
    simp only [Function.comp_def,id_eq,price,depth,depth_rename,K]
    omega
  · omega

private theorem bySource {a b : HF.Formula n} (t : Pf Γ (orF a b) d)
    (l : Pf (a :: Γ) Q e) (r : Pf (b :: Γ) Q e)
    (ha : depth a ≤ 190) (hb : depth b ≤ 190) (hq : depth Q ≤ 4000) :
    Pf Γ Q (max d e+24) := by
  let s := Q.imp .bot
  have h : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have u : Pf (a :: s :: Γ) Q e := l.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have out := (extra s t).mp (ap (extra a h) u).impI
  have bad := h.mp ((r.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [s,price,depth,K]
    omega
  omega

/-- Split the parent before moving its children. The two old justifications
need not make the same choices of existential witnesses. -/
theorem Union.row (u : Union Γ A B W) (hk : k ≤ 1)
    (src : Pf Γ (entryF k W x a b) e)
    (left : Pf (entryF k A x a b :: Γ) P d)
    (right : Pf (entryF k B x a b :: Γ) Q d)
    (ca : Change A W P R) (cb : Change B W Q R)
    (sa : depth P ≤ 4000) (sb : depth Q ≤ 4000) (sr : depth R ≤ 4000) :
    Pf Γ R (max e d + 324000) := by
  have h := splitEntry (d:=200) hk u.split src
  have l := ca.move (u.left.map (Force.addContext Γ _)) left sa sr
  have r := cb.move (u.right.map (Force.addContext Γ _)) right sb sr
  apply pad (bySource (e:=d+323400) h (pad l (by omega)) (pad r (by omega))
    (entrySize hk ..) (entrySize hk ..) sr)
  omega

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan
end
