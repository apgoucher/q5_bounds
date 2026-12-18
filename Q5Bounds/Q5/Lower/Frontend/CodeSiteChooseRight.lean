import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseMono

/-! # A right endpoint in the larger order is live, and a low endpoint is its own cut -/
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

open GraphKit.Orders (cutF edgeF relationF inLevelF dep_in dep_cut dep_edge dep_relation)
open PinBuild
open private Order.spec from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead
variable {s t y a w v u D E z H : Fin n} {σ : Fin 10 → Fin n}

private theorem secondMember (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ax : Pf Γ (ordered x y w) 24) (byz : Pf Γ (ordered a b w) 24)
    (diag : Pf Γ (relationF s b b) 48) : Pf Γ (.mem y D) 555 := by
  let P := ordered a b w
  let Q := ordered x y w
  have E := (eq.push P).push Q
  have h := (E.injective (x:=a) (y:=b) (u:=x) (v:=y) (w:=w)
    (.tail _ List.mem_cons_self) List.mem_cons_self).2
  have m := ap (readCarrier row b).2 diag
  have l := ap (E.mem h (E.refl D)) (extra Q (extra P m))
  exact (l.inlineProof (extra P ax)).inlineProof byz

private theorem endpoint (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ax : Pf Γ (ordered x y w) 24)
    (z : Pf Γ (ex (ex (Order.body s w))) 155) : Pf Γ (.mem y D) 651 := by
  let P := ex (Order.body s w)
  let Q := Order.body s w
  have e := Force.comp (added P Γ) (added Q (P :: Γ.map (rename Fin.succ)))
  have h := Hit.mk z (Order.Compose.small (bodyDepth s w))
  have a := carry e ax
  rw [renameOrdered] at a
  have u := h.opened.opened
  have k := secondMember (eq.map e) (carryCarrier e row) a (a:=1) (b:=0)
    u.left.pf u.right.right.pf
  refine h.elim (p:=.mem y D) (e:=603) ?_ (of_decide_eq_true rfl)
  exact h.opened.elim (p:=.mem y.succ D.succ) (e:=555) (done k)

theorem liveRight (eq : EqEnv Γ) (row : Pf Γ (Pin.carrier D s) 48)
    (ord : Pf Γ (Pin.relation w s) 48)
    (p : Pf Γ (entry w x y) 0) : Pf Γ (.mem y D) 699 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 w.succ)
  have i := added P Γ
  have o := carry i ord
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at o
  have h : Hit Γ (ex P) 0 := ⟨p,of_decide_eq_true rfl⟩
  have u := (Order.spec (P:=edgeF) (C:=w.succ) (s:=s.succ)
    (pad o (by decide)) 0 dep_edge).1
  rw [renameEdge] at u
  exact h.elim (p:=.mem y D) (e:=651)
    (done (endpoint (x:=x.succ) (y:=y.succ) (w:=0) (eq.map i) (carryCarrier i row)
      h.opened.left.pf (ap u h.opened.right.pf))) (of_decide_eq_true rfl)

private theorem inRank (row : Pf Γ (Pin.carrier D s) 48) (v : Pf Γ (.mem y D) 0) :
    Pf Γ (inLevelF y s) 203 := by
  have a := ap (readCarrier row y).1 v
  have j : Hit Γ (ex (Order.record 0 s.succ y.succ y.succ)) 155 :=
    ⟨a,Order.Compose.small (dep_relation s y y)⟩
  refine j.elim (p:=inLevelF y s) (e:=48) ?_ (Order.Compose.small (dep_in ..))
  rw [renIn]
  exact done (unpack j.opened.right.pf).left.pf

private theorem fixedLow (k : Ground Γ) (o : Pf Γ (ordinalFormula t) 536)
    (rank : Pf Γ (inLevelF y t) (2^100+1024)) : Pf Γ (cutF y t y) (2^101) := by
  let p := HF.Formula.mem 0 y.succ
  let P := Order.Compose.belongs 0 y.succ t.succ
  have f := added p Γ
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have u := carry f o
  have z := carry f rank
  rw [renOrd] at u
  rw [renIn] at z
  have j := Decide.NameChild.down (k.map f) u z i
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have a := dep_in 0 t.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Order.Compose.belongs,depth_and,depth]; omega⟩
  have out := (((done i).leftRight (done j)).imp.leftRight (done h.left.pf).imp).all
  exact pad (out (Order.Compose.small (dep_cut y t y))) (by decide)

theorem ownCut (k : CutData Γ E D t s) (row : Pf Γ (Pin.carrier H z) 48)
    (lt : Pf Γ (.mem z t) 512) (u : Pf Γ (.mem y H) 0) (v : Pf Γ (.mem y D) 0) :
    Pf Γ (cutF y t y) (2^101+769) := by
  let P := HF.Formula.mem t s
  have big := inRank k.right v
  have low := inRank row u
  let Q := inLevelF y s
  have lev := levelExists (x:=y) (s:=s) (t:=t)
    (Γ:=Q :: P :: Γ) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have o := extra Q (extra P (ordinal k.reg))
  have g := (k.ground.push P).push Q
  have z := Order.Compose.mono g o lev (extra Q (extra P lt)) (extra Q (extra P low))
  exact ((fixedLow g o z).inlineProof (extra P big)).inlineProof k.lt

/-! # Restriction of edges to earlier conditions at the two retained cutoffs -/
open private Given Given.mk Given.left Given.right Given.pf Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular
open private anchorDepth from Q5Bounds.Q5.Lower.Frontend.ForcingBearing

private theorem downPoint (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ E D t s) (j : Pf Γ (Pin.relation u t) 48)
    (h : Pf Γ (Pin.relation w s) 48)
    (row : Pf Γ (Pin.carrier H z) 48) (lt : Pf Γ (.mem z t) 512)
    (small : Pf Γ (.mem y H) 0)
    (p : Pf Γ (entry w x y) 0) (l : Pf Γ (cutF x t a) 0) :
    Pf Γ (entry u a y) (2^233) := by
  have high := liveRight k.ground.equality k.right h p
  let P := HF.Formula.mem y D
  let Q := cutF y t y
  have right : Pf (P :: Γ) P 0 := get List.mem_cons_self
  have cut := ownCut (k.map (Joint.push Γ P)) (extra P row)
    (extra P lt) (extra P small) right
  have e := Force.comp (Joint.push Γ P) (Joint.push (P :: Γ) Q)
  have r := tableOrder (Force.comp i e) (k.map e) (extra Q (extra P j)) (extra Q (extra P h))
    (extra Q (extra P p)) (extra Q (extra P l)) (extra Q right) (get List.mem_cons_self)
  exact pad ((r.inlineProof cut).inlineProof high) (by decide)

private theorem downAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    (row : Pf Γ (Pin.carrier (σ 1) z) 48) (lt : Pf Γ (.mem z (σ 9)) 512)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y : Fin m)
    (q : Pf Δ (.mem y (g (σ 1))) 0)
    (p : Pf Δ (entry (g (σ 5)) x y) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0) :
    Pf Δ (entry (g (σ 4)) a y) (2^233) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact downPoint (Force.comp i e) (k.map e) j w (carryCarrier e row) (carry e lt) q p ac

private theorem downDepth : depth Saved.downF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem down (i : Force.extend f (context (setupTheory Ω)) Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    (row : Pf Γ (Pin.carrier (σ 1) z) 48) (lt : Pf Γ (.mem z (σ 9)) 512) :
    Pf Γ (rename σ Saved.downF) (2^233+20) := by
  suffices v : Goal Γ (rename σ Saved.downF) (2^233+20) from
    v ((depth_rename ..).le.trans downDepth)
  simp only [Saved.downF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply downAt (σ:=σ) i k l h row lt (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get (.tail _ List.mem_cons_self)
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem q))))))

private theorem gaps {j : Fin 8 → Fin n} (h : Pf Γ (rename j anchor) 0) :
    Pf Γ (.mem (j 2) (j 3)) 512 ∧ Pf Γ (.mem (j 4) (j 5)) 512 := by
  have i := Given.mk h ((depth_rename j anchor).le.trans (anchorDepth.trans (by decide)))
  have u := Given.left (Given.split i)
  have c₁ := Given.left (Given.split (Given.right (Given.split u)))
  have c₂ := Given.right (Given.split c₁)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  exact ⟨pad (Given.pf (Given.left (Given.split c₂))) (by decide),
    pad (Given.pf (Given.left (Given.split c₄))) (by decide)⟩

theorem twoDown {g : Fin 21 → Fin n}
    (i : Force.extend (g ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ) :
    Pf Γ (rename (g ∘ middle) Saved.downF) (2^233+20) ∧
    Pf Γ (rename (g ∘ lastMix) Saved.downF) (2^233+20) := by
  have a := tables i
  have c := (graphFacts i).1
  obtain ⟨_,u,v⟩ := threeCuts ((groundAt Ω).map i) c a
  obtain ⟨x,y⟩ := gaps c
  exact ⟨down (σ:=g ∘ middle) i u a.middle.order a.v.order a.u.carrier x,
    down (σ:=g ∘ lastMix) i v a.v.order a.b.order a.a.carrier y⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
