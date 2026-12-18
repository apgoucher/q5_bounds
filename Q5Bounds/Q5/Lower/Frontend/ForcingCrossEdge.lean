import Q5Bounds.Q5.Lower.Frontend.ForcingCrossRecord
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOrder

/-! # Opening the high diagonal and moving the early one into its history -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry comp T)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (stepF regularF coordinateF inLevelF cutF dep_step
  dep_coord dep_cut dep_raw dep_in dep_triple dep_con dep_fire relationF dep_relation
  edgeF carrierF dep_edge dep_set)
open Prepared.Bearing.HeadSite
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {x y z u v w g s t r a b c i j : Fin n} {f : Fin n → Fin m}
variable {α : Fin 19 → Fin n} {Ω : List (HF.Formula 1)} {R S : Fin n}
open private shortCut from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

private theorem recordComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (h : Hit Γ (Order.record g (α 11) x x) 0)
    (e : Pf Γ (relationF (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226) := by
  let A := history g (α 11)
  let B := stepF g (α 11) x x
  let C := stepF g (α 9) y y
  let Ξ := C :: B :: A :: Γ
  have j : Force.extend id Γ Ξ := comp (push Γ A) (comp (push _ B) (push _ C))
  have p : Pf Ξ A 0 := get (.tail _ (.tail _ List.mem_cons_self))
  have q : Pf Ξ B 0 := get (.tail _ List.mem_cons_self)
  have r : Pf Ξ C 0 := get List.mem_cons_self
  have t := atHistory (g:=g) i reg (PinBuild.historyCut (pad big (by decide)) lt h.left.pf) e
  have k := onHistory (x:=x) (y:=y) (g:=g) (comp i j)
    (extra C (extra B (extra A reg))) (extra C (extra B (extra A big)))
    (carry j lt) p q r c
  have z := comparisonDepth (α 9) (α 11) x c y
  have v := shortCut (extra B (extra A t)) k (small (dep_step ..)) z (by decide)
  have w := shortCut (extra A h.right.pf) v h.right.size z (by decide)
  exact pad (shortCut h.left.pf w h.left.size z (by decide)) (by decide)

private theorem openComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (h : Pf Γ (relationF (α 11) x x) 155)
    (e : Pf Γ (relationF (α 9) y y) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226+48) := by
  let A := Order.witness (α 11) x x
  have j := added A Γ
  have t : Hit Γ (ex A) 155 := ⟨h,small (dep_relation ..)⟩
  have r := carry j reg
  have s := carry j big
  have l := carry j e
  rw [renReg] at r s
  rw [renameRelation] at l
  have w := recordComparison (x:=x.succ) (y:=y.succ) (g:=0)
    (comp i j) r s (carry j lt) t.opened l c.succ
  refine t.elim (p:=comparison (α 9) (α 11) x c y) (e:=2^226) ?_ (comparisonDepth ..)
  simp only [comparison,Line.rename_and,rename,renCut,renameRelation,iffF]
  exact done w

private theorem pointComparison (i : Force.extend α (head Ω) Γ)
    (reg : Pf Γ (regularF (α 9)) 24) (big : Pf Γ (regularF (α 11)) 24)
    (lt : Pf Γ (.mem (α 9) (α 11)) 0)
    (d₁ : Pf Γ (Order.describes carrierF (α 3) (α 9)) 0)
    (d₂ : Pf Γ (Order.describes carrierF (α 14) (α 11)) 0)
    (vx : Pf Γ (.mem x (α 14)) 0) (vy : Pf Γ (.mem y (α 3)) 0) (c : Fin n) :
    Pf Γ (comparison (α 9) (α 11) x c y) (2^226+51) := by
  let P := relationF (α 9) y y
  have h := openComparison (x:=x) (y:=y) (comp i (push Γ P)) (extra P reg)
    (extra P big) (extra P lt) (extra P (diagonalAt d₂ vx)) (get List.mem_cons_self) c
  exact shortCut (diagonalAt d₁ vy) h (small (dep_relation ..)) (comparisonDepth ..) (by decide)

open Prepared Prepared.Bearing

theorem atCarriers (i : Force.extend α (head Ω) Γ)
    (vx : Pf Γ (.mem x (α 14)) T) (vy : Pf Γ (.mem y (α 3)) T) (c : Fin n) :
    Hit Γ (comparison (α 9) (α 11) x c y) (T+48+(2^226+51)) := by
  let A := regularF (α 9)
  let B := regularF (α 11)
  let C := HF.Formula.mem (α 9) (α 11)
  let D := Order.describes carrierF (α 3) (α 9)
  let E := Order.describes carrierF (α 14) (α 11)
  let V := HF.Formula.mem x (α 14)
  let W := HF.Formula.mem y (α 3)
  let Ξ := W :: V :: E :: D :: C :: B :: A :: Γ
  have h : Force.extend id Γ Ξ :=
    Atoms.EqLogic.keep (fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ k)))))))
  have a : Pf Γ A 896 := by
    have t := carry i (heights Ω).1
    rw [renReg] at t
    exact t
  have b : Pf Γ B 896 := by
    have t := carry i (heights Ω).2.1
    rw [renReg] at t
    exact t
  have l : Pf Γ D T := by
    have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
    rw [Line.rename_comp,SetArithmetic.two_map] at t
    exact t
  have r : Pf Γ E (T+48) := by
    have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
    rw [Measure.Pinned.renBinary] at t
    exact t
  have p : Pf Ξ (comparison (α 9) (α 11) x c y) (2^226+51) :=
    pointComparison (x:=x) (y:=y) (comp i h)
      (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))
      (get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
      (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self)))) (get (.tail _ (.tail _ List.mem_cons_self)))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) c
  refine ⟨p.supplyAll (e:=T+48) le_rfl ?_, comparisonDepth ..⟩
  intro u hu
  simp only [Ξ,List.mem_cons] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h'
  · exact pad vy (by decide)
  · exact pad vx (by decide)
  · exact r
  · exact pad l (by decide)
  · exact pad (carry i (heights Ω).2.2) (by decide)
  · exact pad b (by decide)
  · exact pad a (by decide)
  · exact get h'

open private readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly

private theorem upperDescription (i : Force.extend α (head Ω) Γ) :
    Pf Γ (Order.describes edgeF (α 15) (α 11)) (T+48) := by
  have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).2.1
  rw [Measure.Pinned.renBinary] at t
  exact t

private theorem readUpper (i : Force.extend α (head Ω) Γ)
    (v : Pf Γ (entry (α 15) x y) T) : Pf Γ (relationF (α 11) x y) (T+49) := by
  let P := Order.describes edgeF (α 15) (α 11)
  let Q := entry (α 15) x y
  have h := (earlySteps Ω).rules (orderInputs (insert Ω)).equality
  have j := ((inputAt i).push P).push Q
  have z := readEntry (s:=α 11) (R:=α 15) (d:=x) (c:=y) h j
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply ((upperDescription i).cut ((extra P v).cut z)).enlarge _ (by decide)
  have p : depth P ≤ 430 := (depth_rename ..).le.trans (dep_set _ dep_edge)
  have q : depth Q ≤ 40 := of_decide_eq_true rfl
  have k := dep_relation (α 11) x y
  simp only [P,Q,price,depth,K] at p q ⊢
  omega

private theorem validLower (i : Force.extend α (head Ω) Γ)
    (vy : Pf Γ (.mem y (α 3)) T) : Pf Γ (relationF (α 9) y y) (T+155) := by
  let P := Order.describes carrierF (α 3) (α 9)
  let Q := HF.Formula.mem y (α 3)
  have t := carry i (HeadSite.facts (setupTheory (insert Ω))).sourceE
  rw [Line.rename_comp,SetArithmetic.two_map] at t
  have p : Pf Γ P T := t
  have v : Pf (Q :: P :: Γ) (relationF (α 9) y y) 155 :=
    diagonalAt (C:=α 3) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  apply v.supplyAll (e:=T) le_rfl
  intro u hu
  rcases List.mem_cons.mp hu with rfl | h
  · exact vy
  rcases List.mem_cons.mp h with rfl | h
  · exact p
  · exact get h

private theorem writeEdge (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R s) (T+48))
    (pq : Pf Γ (relationF s x y) (T+2^228))
    (qq : Pf Γ (relationF s y y) (T+2^228)) : Pf Γ (entry R x y) (2*T) := by
  let P := Order.describes edgeF R s
  have pair : Order.pairLaw n ∈ Γ := ((headClosed _).map i) _ (inputPairing _)
  have h := writeAt (p:=x) (q:=y) (D:=R) (s:=s) (get (Γ:=P :: Γ) List.mem_cons_self) (.tail _ pair)
    (extra P pq) (extra P qq)
  exact pad (shortCut desc h ((depth_rename ..).le.trans (dep_set _ dep_edge))
    (of_decide_eq_true rfl) (by decide)) (by decide)

/-- A supplied final condition provides a high history for the early target. -/
theorem crossValid (i : Force.extend α (head Ω) Γ)
    (vx : Pf Γ (.mem x (α 14)) T) (vy : Pf Γ (.mem y (α 3)) T) :
    Pf Γ (.mem y (α 14)) (2*T) := by
  let P := Order.describes carrierF (α 14) (α 11)
  have t := carry i (Measure.Pinned.finalComponents (setupTheory (insert Ω))).1
  rw [Measure.Pinned.renBinary] at t
  have desc : Pf Γ P (T+48) := t
  have law : Pf (P :: Γ) P 48 := get List.mem_cons_self
  have w := ap (PinBuild.readCarrier (B:=α 14) (s:=α 11) law y).2
    (extra P (atCarriers i vx vy x).left.pf)
  have size : depth P ≤ 430 :=
    (depth_rename ..).le.trans (dep_set _ ((dep_relation ..).trans (by decide)))
  exact pad (shortCut desc w size (of_decide_eq_true rfl) (by decide)) (by decide)

theorem crossDown (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vy : Pf Γ (.mem y (α 3)) T) (xy : Pf Γ (entry (α 15) x y) T) :
    Pf Γ (entry R c y) (2*T) := by
  have a := (atCarriers i vx vy c).right.ap cut
  have l := ap a.left.pf (readUpper (x:=x) (y:=y) i xy)
  exact writeEdge i desc (pad l (by decide)) (pad (validLower i vy) (by decide))

theorem crossUp (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vy : Pf Γ (.mem y (α 3)) T) (cy : Pf Γ (entry R c y) T) :
    Pf Γ (entry (α 15) x y) (2*T) := by
  have a := atCarriers i vx vy c
  have l := ap (a.right.ap cut).right.pf (readEarly i desc cy)
  exact writeEdge i (upperDescription i) (pad l (by decide)) (pad a.left.pf (by decide))

open private readFinal from Q5Bounds.Q5.Lower.Frontend.ForcingJointUnion

private theorem throughMiddle (i : Force.extend α (head Ω) Γ)
    (u : Pf Γ (relationF (α 11) z x) (T+49))
    (v : Pf Γ (relationF (α 11) x x) (T+49))
    (w : Pf Γ (relationF (α 11) x c) (T+2^227)) :
    Pf Γ (relationF (α 11) z c) (T+2^227+9) := by
  let A := relationF (α 11) z x
  let B := relationF (α 11) x x
  let C := relationF (α 11) x c
  have b := carry i (heights Ω).2.1
  rw [renReg] at b
  have a := (earlySteps Ω).chain (x:=z) (y:=x) (z:=c)
    ((((inputAt i).push A).push B).push C)
    (extra C (extra B (extra A (pad b (by decide)))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have sz := small (dep_relation (α 11) z c)
  have l := shortCut (extra B (extra A w))
    (pad a (show 2^225+186 ≤ T+2^227 by decide)) (small (dep_relation ..)) sz le_rfl
  have t := shortCut (extra A v) l (small (dep_relation ..)) sz (by decide)
  exact shortCut u t (small (dep_relation ..)) sz (by decide)

private theorem belowCut (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vz : Pf Γ (.mem z (α 14)) T) (cut' : Pf Γ (cutF z (α 9) u) 24)
    (zx : Pf Γ (entry (α 15) z x) T)
    (vc : Pf Γ (.mem c (α 3)) T) : Pf Γ (entry R u c) (2*T) := by
  have diag := validLower i vc
  have xc := ap ((atCarriers i vx vc c).right.ap cut).right.pf diag
  have zc := throughMiddle (z:=z) (x:=x) (c:=c) i (readUpper i zx) (readFinal i vx) (pad xc (by decide))
  have uc := ap ((atCarriers i vz vc u).right.ap cut').left.pf zc
  exact writeEdge i desc (pad uc (by decide)) (pad diag (by decide))

/-- Monotonicity holds for any two witnesses of the cut formula. -/
theorem monotoneCut (i : Force.extend α (head Ω) Γ)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vx : Pf Γ (.mem x (α 14)) T) (cut : Pf Γ (cutF x (α 9) c) 24)
    (vz : Pf Γ (.mem z (α 14)) T) (cut' : Pf Γ (cutF z (α 9) u) 24)
    (zx : Pf Γ (entry (α 15) z x) T) : Pf Γ (entry R u c) (2*T+32) := by
  let P := HF.Formula.mem c (α 3)
  have h := belowCut (x:=x) (z:=z) (c:=c) (u:=u) (R:=R) (comp i (push Γ P))
    (extra P desc) (extra P vx) (extra P cut) (extra P vz) (extra P cut') (extra P zx)
    (get List.mem_cons_self)
  exact pad (shortCut (validCutAt i vx cut) h (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) le_rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Joint.Ordinals
end
