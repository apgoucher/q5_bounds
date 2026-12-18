import Q5Bounds.Q5.Lower.Frontend.ForcingPinApplyLaws

/-! # Applying the eight laws at arbitrary condition and cut slots -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open GraphKit.Orders (cutF)
open Order.Compose (renCut)
open Pin (P)
namespace Saved
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 10 → Fin n}

theorem square (a : At Γ f sourceF 512) (b : At Γ f weakerF 512)
    (c : At Γ f commuteF 512) :
    Pin.Square Γ (f 0) (f 1) (f 2) (f 4) (f 6) (f 8) (f 9) := by
  constructor
  · intro p r vp pr
    unfold sourceF at a
    have h := ((a.inst p).inst r).pf
    simp only [rename,renCut] at h
    exact pad (ap (ap h vp) pr) (by decide)
  · intro p x r vp px vr rp
    unfold weakerF at b
    have h := (((b.inst p).inst x).inst r).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vp) px) vr) rp) (by decide)
  · intro p x y z vp py px yz
    unfold commuteF at c
    have h := ((((c.inst p).inst x).inst y).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vp) py) px) yz) (by decide)

theorem projection (a : At Γ f validF 512) (b : At Γ f monoF 512)
    (c : At Γ f downF 512) (d : At Γ f upF 512) :
    Pin.Projection Γ (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 9) := by
  constructor
  · intro t r vt tr
    unfold validF at a
    have h := ((a.inst t).inst r).pf
    simp only [rename,renCut] at h
    exact pad (ap (ap h vt) tr) (by decide)
  · intro t r x z vt vx tx tr xz
    unfold monoF at b
    have h := ((((b.inst t).inst r).inst x).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact Pin.applyMono (pad (ap (ap (ap h vt) tx) tr) (by decide)) vx xz
  · intro t r p vt vp tp tr
    unfold downF at c
    have h := (((c.inst t).inst r).inst p).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap h vt) vp) tp) tr) (by decide)
  · intro t r p y z vt vp py tr yz
    unfold upF at d
    have h := (((((d.inst t).inst r).inst p).inst y).inst z).pf
    simp only [rename,renCut,Order.renameEntry] at h
    exact pad (ap (ap (ap (ap (ap h vt) vp) py) tr) yz) (by decide)

theorem trigger (a : At Γ f triggerF 512) :
    Pin.Trigger Γ (f 1) (f 3) (f 5) (f 6) (f 7) (f 9) := by
  intro p t y b vp vt tq tp py yb
  unfold triggerF at a
  have h := ((((a.inst p).inst t).inst y).inst b).pf
  simp only [rename,renCut,Order.renameEntry] at h
  exact pad (ap (ap (ap (ap (ap (ap h vp) vt) tq) tp) py) yb) (by decide)

/-- A single proof in the original scope supplies both the order
projections and the conditional trigger in every extended scope. -/
theorem rules (h : At Γ f laws 256) :
    Pin.Rules Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) := by
  intro m Δ σ i
  have w := h.map i
  unfold laws at w
  obtain ⟨a,w⟩ := w.split
  obtain ⟨b,w⟩ := w.split
  obtain ⟨c,w⟩ := w.split
  obtain ⟨d,w⟩ := w.split
  obtain ⟨e,w⟩ := w.split
  obtain ⟨g,w⟩ := w.split
  obtain ⟨j,k⟩ := w.split
  exact ⟨square (a.raise (by decide)) (b.raise (by decide)) (c.raise (by decide)),
    projection (d.raise (by decide)) (e.raise (by decide)) (g.raise (by decide))
      (j.raise (by decide)), trigger (k.raise (by decide))⟩

end Saved

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
