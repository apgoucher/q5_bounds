import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMix
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureComponents

/-! # Moving the literal cut along one arrow of the retained graph

Entry at the old cut gives a temporary output. Apply the stored
ternary move to the cut formula, identify the output by Extensionality
and return an edge to the very cut supplied by the caller. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Source.Forcing.Realize (tests)
open Measure.Pinned (Registry image)
open GraphKit.Orders (cutF dep_cut)
variable {e p q a y u v t : Fin n} {σ : Fin 10 → Fin n}

open private Measure.Pinned.Signed.sendTri Measure.Pinned.Signed.tri
  from Q5Bounds.Q5.Lower.Frontend.ForcingSignedMoves

private theorem cutSub (h : Pf Γ (cutF p t a) 0) (k : Pf Γ (cutF p t b) 0) :
    Pf (Γ.map (rename Fin.succ)) ((HF.Formula.mem 0 a.succ).imp (.mem 0 b.succ)) 30 := by
  have l := (Hit.mk h (Order.Compose.small (dep_cut ..))).fresh.left.start
  have r := (Hit.mk k (Order.Compose.small (dep_cut ..))).fresh.right
  exact (done (ap (extra _ r.pf) l.pf)).imp (by simp only [depth]; decide)

private theorem cutEq (H : Measure.Pinned.Equality Γ)
    (h : Pf Γ (cutF p t a) 0) (k : Pf Γ (cutF p t b) 0) :
    Pf Γ (.eq a b) 59 := by
  have j := (cutSub h k).andI (cutSub k h) (of_decide_eq_true rfl)
  have l := (Deriv.allI (Δ:=Γ) j).enlarge (show _ ≤ K from of_decide_eq_true rfl) le_rfl
  exact ap (Decide.CheckUnique.extAt (get (d:=0) H.ext) a b) l

private theorem moveCut (g : Registry Γ e) (l : Pf Γ (entry e t u) 512)
    (py : Pf Γ (entry e p y) 0) (ac : Pf Γ (entry e a c) 0)
    (pa : Pf Γ (cutF p t a) 0) : Pf Γ (cutF y u c) 1122 := by
  let Φ := cutF (0 : Fin 3) 1 2
  have m : Clause.move Φ ∈ tests.clauses :=
    List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
  have h : Measure.Pinned.Signed.tri Φ p t a = cutF p t a := by
    rw [Measure.Pinned.Signed.tri]; dsimp only [Φ]; rw [renCut]; rfl
  have b := Measure.Pinned.Signed.sendTri (h:=1024) g m ((dep_cut ..).trans (by decide))
    (by decide) (pad py (by decide)) (pad l (by decide))
      (pad ac (by decide)) (pad (h.symm ▸ pa) (by decide))
  rw [Measure.Pinned.Signed.tri] at b
  dsimp only [Φ] at b
  rw [renCut] at b
  exact b

private theorem atImage (g : Registry Γ e) (H : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry e t u) 512)
    (py : Pf Γ (entry e p y) 0) (ac : Pf Γ (entry e a c) 0)
    (pa : Pf Γ (cutF p t a) 0) (yb : Pf Γ (cutF y u b) 0) :
    Pf Γ (entry e a b) 1539 := by
  let v := cutF y u c
  have i : Force.extend id Γ (v :: Γ) := Atoms.EqLogic.keep (fun _ h => .tail _ h)
  have m : Pf (v :: Γ) v 0 := get List.mem_cons_self
  have k := cutEq (H.map i) m (extra v yb)
  have t := (H.map i).rewriteEntry (h:=0)
    (pad ((H.map i).eq.refl a) (by decide)) k (extra v ac)
  exact t.inlineProof (moveCut g l py ac pa)

theorem commutePoint (g : Registry Γ e) (H : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry e t u) 512) (existsImage : Pf Γ (image e a) (2^105))
    (py : Pf Γ (entry e p y) 0) (pa : Pf Γ (cutF p t a) 0) (yb : Pf Γ (cutF y u b) 0) :
    Pf Γ (entry e a b) (2^105+48) := by
  let X := entry e.succ a.succ 0
  have k := added X Γ
  have c := carry k pa
  have d := carry k yb
  rw [renCut] at c d
  have v := atImage (g.map k) (H.map k) (t:=t.succ) (u:=u.succ) (p:=p.succ)
    (y:=y.succ) (a:=a.succ) (c:=0) (b:=b.succ) (carry k l) (carry k py)
    (get List.mem_cons_self) c d
  exact existsImage.exE (q:=entry e a b) v (of_decide_eq_true rfl) (of_decide_eq_true rfl)

/-- Closure under the graph for members of one source carrier. -/
def Images (Γ : List (HF.Formula n)) (e A : Fin n) :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m}, Force.extend g Γ Δ →
    ∀ a, Pf Δ (.mem a (g A)) (2^100+2330) → Pf Δ (image (g e) a) (2^105)

private theorem commuteAt
    (gr : Registry Γ (σ 6)) (E : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry (σ 6) (σ 8) (σ 9)) 512)
    (src : Pf Γ (rename σ Saved.sourceF) (2^100+2323))
    (has : Images Γ (σ 6) (σ 0))
    {g : Fin n → Fin m} (i : Force.extend g Γ Δ)
    (p a y b : Fin m)
    (v : Pf Δ (.mem p (g (σ 1))) 0)
    (py : Pf Δ (entry (g (σ 6)) p y) 0)
    (pa : Pf Δ (cutF p (g (σ 8)) a) 0)
    (yb : Pf Δ (cutF y (g (σ 9)) b) 0) :
    Pf Δ (entry (g (σ 6)) a b) (2^105+48) := by
  have r : Saved.At Γ σ Saved.sourceF (2^100+2323) :=
    ⟨src, PinBuild.sourceDepth.trans (by decide)⟩
  unfold Saved.sourceF at r
  have k := (((r.map i).inst p).inst a).pf
  simp only [rename,renCut] at k
  have u := has i a (pad (ap (ap k v) pa) (by decide))
  exact commutePoint (gr.map i) (E.map i) (carry i l) u py pa yb

private theorem commuteDepth : depth Saved.commuteF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and] at h
  omega

theorem commute
    (gr : Registry Γ (σ 6)) (E : Measure.Pinned.Equality Γ)
    (l : Pf Γ (entry (σ 6) (σ 8) (σ 9)) 512)
    (src : Pf Γ (rename σ Saved.sourceF) (2^100+2323))
    (has : Images Γ (σ 6) (σ 0)) :
    Pf Γ (rename σ Saved.commuteF) (2^105+72) := by
  suffices h : Goal Γ (rename σ Saved.commuteF) (2^105+72) from
    h ((depth_rename ..).le.trans commuteDepth)
  simp only [Saved.commuteF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply commuteAt (σ:=σ) gr E l src has
    (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 3 2 1 0
  · exact get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q)))))))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
