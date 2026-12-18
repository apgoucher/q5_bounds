import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseEight
import Q5Bounds.Q5.Lower.Frontend.CodeJointLow
import Q5Bounds.Q5.Lower.Frontend.ForcingJointSub

/-! # Weakening the upper endpoint to its cut in the same order -/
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

open GraphKit.Orders (cutF regularF relationF inLevelF dep_in dep_cut dep_relation)
open PinBuild
open Search.Reflection.Operation.Forward.Joint
open private LowTag.Cut.ofDiagonal LowTag.projected
  from Q5Bounds.Q5.Lower.Frontend.CodeJointLow
open private Decide.NameChild.existsLevel from Q5Bounds.Q5.Lower.Frontend.CodeNameChildLevel
open private inRank from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight
variable {s t y a w v u D E z H : Fin n} {σ : Fin 10 → Fin n}

private theorem validAtLevel (k : Ground Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 24)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (v : Pf Γ (relationF s y y) 513) (cut : Hit Γ (cutF y t a) 24)
    (hi : Pf Γ (level s L) 24) :
    Pf Γ (relationF s a a) (2^106+168) := by
  let P := level t.succ 0
  have j := added P Γ
  have m := carry j reg
  have l := carry j all
  have q := carry j v
  rw [renReg] at m
  rw [rename,LowTag.renClaim] at l
  rw [renameRelation] at q
  have f : Decide.CheckRank.Frame Γ s L := ⟨k,big,hi⟩
  have c : LowTag.Cut (P :: Γ.map (rename Fin.succ)) y.succ t.succ 0 a.succ :=
    ⟨⟨k.map j,m,get List.mem_cons_self⟩,cut.shiftCut j,l⟩
  have d := LowTag.Cut.ofDiagonal c (f.map j) (carry j lt) q
  have low := levelBelow hi lt
  have hl : Hit Γ (ex P) 248 :=
    ⟨low,by have r := levelDepth t.succ 0; rw [depth_ex]; unfold P; omega⟩
  refine hl.elim (p:=relationF s a a) (e:=2^106+120) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  exact done d.right.right.pf

private theorem staysValid (k : Ground Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 24)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 0) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s a a) (2^106+216) := by
  let P := level s.succ 0
  have j := added P Γ
  have m := carry j reg
  have h := carry j big
  have l := carry j all
  have q := carry j (ap (readCarrier row y).1 v)
  have w := carry j cut
  rw [renReg] at m h
  rw [rename,LowTag.renClaim] at l
  rw [renameRelation] at q
  rw [renCut] at w
  have z := Decide.NameChild.existsLevel (inRank row v)
  refine z.elim (p:=relationF s a a) (e:=2^106+168) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  exact done (validAtLevel (L:=0) (k.map j) m h (carry j lt) l (pad q (by decide))
    ⟨pad w (by decide),Order.Compose.small (dep_cut ..)⟩ (get List.mem_cons_self))

private theorem weakenRel (p : Pf Γ (relationF s x y) 0)
    (rank : Pf Γ (inLevelF a s) (2^120)) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s x a) (2^120+170) := by
  let P := Order.record 0 s.succ x.succ y.succ
  have j := added P Γ
  have h : Hit Γ (cutF y t a) 0 := ⟨cut,Order.Compose.small (dep_cut ..)⟩
  have inc : Pf Γ (Order.Compose.sub a y) 512 :=
    pad ((done h.fresh.left.start.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)
  have v : Hit Γ (ex P) 0 := ⟨p,Order.Compose.small (dep_relation ..)⟩
  have u := Order.Compose.Joint.shrink (z:=a.succ) (pad v.opened.right.pf (by decide))
    (carry j inc) (Rank.carryIn j rank)
  refine v.elim (p:=relationF s x a) (e:=2^120+122) ?_ (Order.Compose.small (dep_relation ..))
  rw [renameRelation]
  apply Goal.witness (d:=2^120+110) (P:=Order.record 0 s.succ.succ x.succ.succ a.succ.succ) 0
  rw [renameRecord]
  exact (done v.opened.left.pf).leftRight (done u)

private theorem restrictRight (k : Ground Γ)
    (reg : Pf Γ (regularF t) 512) (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 699) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (relationF s a a) (2^108) := by
  let A := regularF t
  let B := regularF s
  let C := HF.Formula.mem t s
  let R := HF.Formula.mem y D
  have u := staysValid ((((k.push A).push B).push C).push R)
    (t:=t) (s:=s) (D:=D) (y:=y)
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (extra R (extra C (extra B (extra A all)))) (extra R (extra C (extra B (extra A row))))
    (get List.mem_cons_self) (extra R (extra C (extra B (extra A cut))))
  have z := u.inlineProof (extra C (extra B (extra A v)))
  exact pad (((z.inlineProof (extra B (extra A lt))).inlineProof (extra A big)).inlineProof reg)
    (by decide)

private theorem lowerTarget (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF t) 512) (big : Pf Γ (regularF s) 512) (lt : Pf Γ (.mem t s) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier D s) 48) (ord : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) (cut : Pf Γ (cutF y t a) 0) :
    Pf Γ (entry w x a) (2^233) := by
  have k := (groundAt Ω).map i
  have diag := restrictRight k reg big lt all row (liveRight k.equality row ord p) cut
  let P := HF.Formula.mem a D
  have av := ap (readCarrier row a).2 diag
  have rank := (inRank (extra P row) (y:=a) (get List.mem_cons_self)).inlineProof av
  let Q := relationF s x y
  have out := weakenRel (s:=s) (x:=x) (y:=y) (get (u:=Q) List.mem_cons_self)
    (extra Q (pad rank (by decide))) (extra Q cut)
  have ab := out.inlineProof (readOrder i ord p)
  exact pad (writeOrder (d:=2^231) i ord (pad ab (by decide)) (pad diag (by decide))) (by decide)

private theorem weakenAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (big : Pf Γ (regularF (σ 9)) 512)
    (lt : Pf Γ (.mem (σ 8) (σ 9)) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier (σ 2) (σ 9)) 48) (ord : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (p a r : Fin m)
    (cut : Pf Δ (cutF p (g (σ 8)) a) 0)
    (edge : Pf Δ (entry (g (σ 4)) r p) 0) :
    Pf Δ (entry (g (σ 4)) r a) (2^233) := by
  have j := carry e reg
  have b := carry e big
  have h := carry e all
  have w := carry e ord
  rw [renReg] at j b
  rw [rename,LowTag.renClaim] at h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at w
  exact lowerTarget (Force.comp i e) j b (carry e lt) h (carryCarrier e row) w edge cut

private theorem weakDepth : depth Saved.weakerF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and] at h
  omega

theorem weaker (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF (σ 8)) 512) (big : Pf Γ (regularF (σ 9)) 512)
    (lt : Pf Γ (.mem (σ 8) (σ 9)) 1024)
    (all : Pf Γ (.all (LowTag.claim 0)) (2^101))
    (row : Pf Γ (Pin.carrier (σ 2) (σ 9)) 48)
    (ord : Pf Γ (Pin.relation (σ 4) (σ 9)) 48) :
    Pf Γ (rename σ Saved.weakerF) (2^233+20) := by
  suffices v : Goal Γ (rename σ Saved.weakerF) (2^233+20) from
    v ((depth_rename ..).le.trans weakDepth)
  simp only [Saved.weakerF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply weakenAt (σ:=σ) i reg big lt all row ord (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem q))))))

open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing
open private gaps from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseRight

private theorem firstGap {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 1) (j 2)) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  exact pad (Given.pf (Given.left (Given.split c₁))) (by decide)

theorem twoWeaker {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (law : closedAtInput LowTag.law ∈ Ω) :
    Pf Γ (rename (g ∘ middle) Saved.weakerF) (2^233+20) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.weakerF) (2^233+20) := by
  have a := tables i
  have c := (graphFacts i).1
  have k := (groundAt Ω).map i
  have t := original i _ (.tail _ (setupKept law))
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (g ∘ shiftSlots 19 2) 18) ∘
    Fin.elim0 = Fin.elim0 from funext fun i => i.elim0] at t
  have all := LowTag.proveAll k t
  obtain ⟨u,v,w⟩ := threeCuts k c a
  have start := firstGap c
  have j := (gaps c).1
  have mid := Order.Compose.trans (ordinal v.reg) j start
  have last := Order.Compose.trans (ordinal w.reg) v.lt j
  exact ⟨weaker (σ:=g ∘ middle) i (firstData c).1 v.reg (pad mid (by decide)) all
      a.middle.carrier a.middle.order,
    weaker (σ:=g ∘ lastMix) i u.reg w.reg (pad last (by decide)) all a.v.carrier a.v.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
