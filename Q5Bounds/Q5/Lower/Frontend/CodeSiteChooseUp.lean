import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSix
import Q5Bounds.Q5.Lower.Frontend.ForcingCrossHistory

/-! # Upward projection for arbitrary pairs of retained tables

The history for the high condition supplies one common history for the
early comparison and its right endpoint. Only the restriction at the
lower height is needed to synchronize the two earlier witnesses. -/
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

open GraphKit.Orders (cutF regularF stepF relationF dep_step dep_cut dep_relation)
open PinBuild
open Order.Compose.Joint
variable {s t y a w v u D E z H g : Fin n} {σ : Fin 10 → Fin n}

private theorem atHistory (i : Force.extend f (context (setupTheory Ω)) Γ)
    (reg : Pf Γ (regularF s) 24) (hg : Pf Γ (Order.history g s) 573)
    (p : Pf Γ (relationF s x y) 0) : Pf Γ (stepF g s x y) (2^225+52) := by
  let W := Order.witness s x y
  have j := added W Γ
  let σ : Fin 6 → Fin (n+1) := Fin.cases s.succ (Fin.cases g.succ (Fin.cases 0
    (Fin.cases x.succ (Fin.cases y.succ (fun _ => (f 18).succ)))))
  have k : Order.Inputs (setupTheory Ω) Γ (f 18) := fun _ q => original i _ (.tail _ q)
  have l : Order.Steps (setupTheory Ω) :=
    Order.fromOrdinary (inputKept (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (setupOrder Ω)
  have t := carry ((k.next W).fill σ rfl) l.changeHistory
  simp only [rename,regularF,Line.rename_comp,renameHistory,renameStep] at t
  have u := carry j reg
  have v := carry j hg
  rw [renReg] at u
  rw [renameHistory] at v
  have h : Hit Γ (ex W) 0 := ⟨p,Order.Compose.small (dep_relation ..)⟩
  have b := ap (ap (ap (ap t u) v) h.opened.left.pf) h.opened.right.pf
  refine h.elim (p:=stepF g s x y) (e:=2^225+4) ?_ (Order.Compose.small (dep_step ..))
  rw [renameStep]
  exact done b

private theorem atUpper (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (hist : Pf Γ (Order.history g s) 0) (hi : Pf Γ (stepF g s x x) 0)
    (low : Pf Γ (stepF g t a y) 0) (early : Pf Γ (stepF g t y y) 0)
    (cut : Hit Γ (cutF x t a) 24) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^201) := by
  have rev : Reverse Γ t := env.reverse (pad (ordOfReg reg) (by decide))
  have u := stepUp env.ground rev reg big lt hist hi early cut low
  have lim := crossBounds env.ground rev reg hi early
  have diag := Ordinals.asRelation (pad hist (by decide))
    (lim.liftStep early (highLevel env.ground big lt hi early))
  have step := Ordinals.asRelation (pad hist (by decide)) (pad u (by decide))
  exact pad (writeOrder i ord step diag) (by decide)

private theorem synchronize (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (rec₀ : Hit Γ (Order.record g s x x) 0)
    (low : Pf Γ (relationF t a y) 0) (early : Pf Γ (relationF t y y) 0)
    (cut : Hit Γ (cutF x t a) 24) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^227) := by
  have h := historyCut (pad big (by decide)) lt rec₀.left.pf
  have p := atHistory i reg h low
  have q := atHistory i reg h early
  let A := Order.history g s
  let B := stepF g s x x
  let C := stepF g t a y
  let D := stepF g t y y
  have j := Force.comp (Joint.push Γ A) (Force.comp (Joint.push _ B) (Force.comp (Joint.push _ C) (Joint.push _ D)))
  have v := atUpper (t:=t) (s:=s) (x:=x) (a:=a) (y:=y) (g:=g) (w:=w)
    (Force.comp i j) (env.map j)
    (extra D (extra C (extra B (extra A reg)))) (extra D (extra C (extra B (extra A big))))
    (carry j lt) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (cut.shiftCut j) (extra D (extra C (extra B (extra A ord))))
  have u := (v.inlineProof (extra C (extra B (extra A q)))).inlineProof (extra B (extra A p))
  exact pad ((u.inlineProof (extra A rec₀.right.pf)).inlineProof rec₀.left.pf) (by decide)

private theorem raiseEntry (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF t) 24) (big : Pf Γ (regularF s) 24) (lt : Pf Γ (.mem t s) 0)
    (hi : Pf Γ (relationF s x x) 155)
    (low : Pf Γ (relationF t a y) 0) (early : Pf Γ (relationF t y y) 0)
    (cut : Pf Γ (cutF x t a) 0) (ord : Pf Γ (Pin.relation w s) 48) :
    Pf Γ (entry w x y) (2^227+48) := by
  let P := Order.record 0 s.succ x.succ x.succ
  have j := added P Γ
  have z : Hit Γ (ex P) 155 := ⟨hi,Order.Compose.small (dep_relation s x x)⟩
  have reg' := carry j reg
  have big' := carry j big
  have l := carry j low
  have u := carry j early
  have c := carry j cut
  have o := carry j ord
  rw [renReg] at reg' big'
  rw [renameRelation] at l u
  rw [renCut] at c
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at o
  refine z.elim (p:=entry w x y) (e:=2^227) ?_ (of_decide_eq_true rfl)
  rw [Order.renameEntry]
  exact done (synchronize (w:=w.succ) (Force.comp i j) (env.map j) reg' big' (carry j lt)
    z.opened l u ⟨pad c (by decide),Order.Compose.small (dep_cut ..)⟩ o)

private theorem upperTable (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ) (k : CutData Γ E D t s)
    (j : Pf Γ (Pin.relation u t) 48) (h : Pf Γ (Pin.relation w s) 48)
    (v : Pf Γ (.mem x D) 0) (l : Pf Γ (cutF x t a) 0)
    (p : Pf Γ (entry u a y) 0) : Pf Γ (entry w x y) (2^232) := by
  have hi := ap (readCarrier k.right x).1 v
  have early := ap (readCarrier k.left y).1 (liveRight k.ground.equality k.left j p)
  have low := readOrder i j p
  let A := relationF t a y
  let B := relationF t y y
  let C := regularF t
  let D := regularF s
  let F := HF.Formula.mem t s
  have e := Force.comp (Joint.push Γ A) (Force.comp (Joint.push _ B)
    (Force.comp (Joint.push _ C) (Force.comp (Joint.push _ D) (Joint.push _ F))))
  have q := raiseEntry (t:=t) (s:=s) (x:=x) (a:=a) (y:=y) (w:=w)
    (Force.comp i e) (env.map e)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self) (extra F (extra D (extra C (extra B (extra A hi)))))
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (extra F (extra D (extra C (extra B (extra A l)))))
    (extra F (extra D (extra C (extra B (extra A h)))))
  have q₀ := q.inlineProof (extra D (extra C (extra B (extra A k.lt))))
  have q₁ := (q₀.inlineProof (extra C (extra B (extra A k.big)))).inlineProof (extra B (extra A k.reg))
  exact pad ((q₁.inlineProof (extra A early)).inlineProof low) (by decide)

private theorem upAt (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48)
    {g : Fin n → Fin m} (e : Force.extend g Γ Δ) (x a y : Fin m)
    (v : Pf Δ (.mem x (g (σ 3))) 0)
    (ac : Pf Δ (cutF x (g (σ 9)) a) 0)
    (p : Pf Δ (entry (g (σ 4)) a y) 0) :
    Pf Δ (entry (g (σ 5)) x y) (2^232) := by
  have j := carry e l
  have w := carry e h
  rw [Pin.relation,Line.rename_comp,SetArithmetic.two_map] at j w
  exact upperTable (Force.comp i e) (env.map e) (k.map e) j w v ac p

private theorem upDepth : depth Saved.upF ≤ 430 := by
  have h := Saved.lawsDepth
  rw [Saved.laws,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and,depth_and] at h
  omega

theorem upward (i : Force.extend f (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ)
    (k : CutData Γ (σ 2) (σ 3) (σ 9) s) (l : Pf Γ (Pin.relation (σ 4) (σ 9)) 48)
    (h : Pf Γ (Pin.relation (σ 5) s) 48) :
    Pf Γ (rename σ Saved.upF) (2^232+32) := by
  suffices v : Goal Γ (rename σ Saved.upF) (2^232+32) from
    v ((depth_rename ..).le.trans upDepth)
  simp only [Saved.upF,rename,renCut,Order.renameEntry]
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply done
  apply upAt (σ:=σ) i env k l h
    (g:=Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 4 3 0
  · exact get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  · exact get (.tail _ (.tail _ List.mem_cons_self))
  · exact get List.mem_cons_self
  · intro p q
    rw [←Line.rename_comp,←Line.rename_comp,←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem q))))))))))

theorem twoUp {r : Fin 21 → Fin n}
    (i : Force.extend (r ∘ shiftSlots 19 2) (context (setupTheory Ω)) Γ)
    (env : Ordinals.Inputs Γ) :
    Pf Γ (rename (r ∘ middle) Saved.upF) (2^232+32) ∧
    Pf Γ (rename (r ∘ lastMix) Saved.upF) (2^232+32) := by
  have a := tables i
  obtain ⟨_,u,v⟩ := threeCuts env.ground (graphFacts i).1 a
  exact ⟨upward (σ:=r ∘ middle) i env u a.middle.order a.v.order,
    upward (σ:=r ∘ lastMix) i env v a.v.order a.b.order⟩

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five
end
