import Q5Bounds.Q5.Lower.Frontend.CodeRowMPContext

/-! # From agreement of histories below a node to agreement at the node -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open Strong (test before agrees agreementAt beforeAt Progressive)
open DecoderLookup (iffF iffDepth entryDepth)

def same (g h i : Fin n) : HF.Formula n :=
  .all (iffF (entry g.succ i.succ 0) (entry h.succ i.succ 0))

def below (g h i : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 i.succ) (same g.succ h.succ 0))

theorem sameDepth (g h i : Fin n) : depth (same g h i) = 29 := by
  simp only [same,depth,iffDepth,entryDepth]
  decide

theorem belowDepth (g h i : Fin n) : depth (below g h i) = 31 := by
  rw [below,depth,depth,depth,sameDepth]
  decide

theorem sameMap (f : Fin n → Fin m) (g h i : Fin n) :
    rename f (same g h i) = same (f g) (f h) (f i) := by
  simp only [same,iffF,rename,Line.rename_and,Order.renameEntry]
  rfl

theorem belowMap (f : Fin n → Fin m) (g h i : Fin n) :
    rename f (below g h i) = below (f g) (f h) (f i) := by
  rw [below,rename,rename,rename,sameMap]
  rfl

theorem atPrefix (σ : Fin 4 → Fin n) (j : Fin n) :
    prefixAt σ j = .all (.imp (.mem 0 j.succ) (.imp (.mem 0 (σ 2).succ)
      (same (σ 0).succ (σ 1).succ 0))) := by
  rw [prefixAt,beforeAt,agreementAt]
  rfl

theorem strip {σ : Fin 4 → Fin n} (old : Pf Γ (prefixAt σ j) 51)
    (small : Pf (.mem 0 j.succ :: Γ.map (rename Fin.succ)) (.mem 0 (σ 2).succ) 67000) :
    Pf Γ (below (σ 0) (σ 1) j) 67100 := by
  have z := fit ((prefixDepth σ j).le.trans (by decide))
  rw [atPrefix] at old z
  have k := old.fresh.enlarge (max_le le_rfl z) le_rfl
  have r := ap (ap (extra (.mem 0 j.succ) k) (get (d:=0) List.mem_cons_self)) small
  apply r.impI.allI.enlarge
  · simp only [price,depth,sameDepth]
    decide
  · decide

/-- Purely local preservation under agreement on the entries below the current node. -/
def Congruent : Prop := ∀ {n : Nat} {Γ : List (HF.Formula n)} {U D i g h x : Fin n},
    Pf Γ (below g h i) 67100 → Pf Γ (step U D g i x) 128 →
    Pf Γ (step U D h i x) 500000

theorem reverseBelow (b : Pf Γ (below g h i) 67100) :
    Pf Γ (below h g i) 67300 := by
  let m := HF.Formula.mem 0 i.succ
  have s := ap (extra m (b.fresh.enlarge (max_le le_rfl
    (fit ((belowDepth g h i).le.trans (by decide)))) le_rfl))
      (get (d:=0) List.mem_cons_self)
  have t := s.fresh.enlarge (max_le le_rfl
    (fit ((sameDepth g.succ h.succ 0).le.trans (by decide)))) le_rfl
  have q := (t.right (fit (by simp only [depth_and,depth,entryDepth]; decide))).andI
    (t.left (fit (by simp only [depth_and,depth,entryDepth]; decide)))
    (fit (by simp only [depth_and,depth,entryDepth]; decide))
  apply q.allI.impI.allI.enlarge
  · simp only [price,depth,depth_and,m,entryDepth]
    decide
  · decide

private theorem one (cong : Congruent) (b : Pf Γ (below g h i) d)
    (l : Pf Γ (point U D g i) 8) (r : Pf Γ (point U D h i) 8)
    (x : Fin n) : Pf Γ ((entry g i x).imp (entry h i x)) (d+500010) := by
  have u := read (x:=x) (extra (entry g i x) l) (get (d:=0) List.mem_cons_self)
  have v := cong (Γ:=below g h i :: entry g i x :: Γ) (g:=g) (h:=h) (get List.mem_cons_self)
    (extra (below g h i) (pad u (by decide)))
  have k := write (extra (entry g i x) r) (v.inlineProof (extra _ b))
  exact pad (Recognize.close (by rw [entryDepth]; decide) (by rw [entryDepth]; decide) k) (by omega)

private theorem atCommon (cong : Congruent) (b : Pf Γ (below g h i) 67100)
    (l : Pf Γ (point U D g i) 8) (r : Pf Γ (point U D h i) 8) :
    Pf Γ (same g h i) 600000 := by
  have u := b.subst Fin.succ
  have v := l.subst Fin.succ
  have w := r.subst Fin.succ
  rw [belowMap] at u
  rw [pointMap] at v w
  have a := one cong u v w 0
  have z := one cong (reverseBelow u) w v 0
  have t := a.andI z (fit (by simp only [depth_and,depth,entryDepth]; decide))
  exact t.allI.enlarge (max_le le_rfl
    (fit ((sameDepth h g i).le.trans (by decide)))) (by decide)

theorem progress (cong : Congruent) (A : Context Γ U) (ni : Pf Γ (number i) 512)
    (l : Pf Γ (hist U D g i) 0) (r : Pf Γ (hist U D h i) 0) :
    Progressive Γ agrees (Decoder.four g h i i) (2^227) := by
  intro m Δ f ext j nj old
  let v := HF.Formula.mem j (f i)
  have k := Force.addContext Δ v
  have t := bind (v :: Δ) (.mem 0 j.succ)
  have E := A.map (Force.comp ext k)
  have d := (E.map t).trans (numMap t (extra v nj)) (numMap t (extra v (numMap ext ni)))
    (a:=0) (get (d:=0) List.mem_cons_self) (Strong.raise (.mem 0 j.succ) (get (p:=v) (Γ:=v::Δ) (d:=0) List.mem_cons_self))
  have b := strip (extra v old) d
  have l' := carry ext l
  have r' := carry ext r
  rw [histMap] at l' r'
  have w : Pf (v :: Δ) v 0 := get List.mem_cons_self
  have c := atCommon cong b (pad (atPoint (extra v l') w) (by decide))
    (pad (atPoint (extra v r') w) (by decide))
  rw [agreementAt]
  exact pad (Recognize.close (p:=v) (r:=same (f g) (f h) j)
    (of_decide_eq_true rfl) (by rw [sameDepth]; decide) c) (by decide)

theorem replacement (arith : Arithmetic) (cong : Congruent) : Replace := by
  intro n Γ U D g h i x A ni l r stepH
  let B := hist U D g i
  let C := hist U D h i
  have e := Force.comp (Force.addContext Γ B) (Force.addContext (B :: Γ) C)
  have E := A.map e
  have u := extra C (extra B ni)
  have p : Progressive (C :: B :: Γ) agrees (Decoder.four h g i i) (2^227) :=
    progress (g:=h) (h:=g) (D:=D) cong E u
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have pre := induct arith E p u
  have z := strip (j:=i) (σ:=Decoder.four h g i i)
    (get (Γ:=prefixAt (Decoder.four h g i i) i :: C :: B :: Γ) List.mem_cons_self)
    (get List.mem_cons_self)
  have k := cong (U:=U) (D:=D) (x:=x) z (extra _ (extra C (extra B (pad stepH (by decide)))))
  exact pad (((k.inlineProof pre).inlineProof (extra _ r)).inlineProof l) (by decide)

theorem fromArithmetic (p : Needed) (arith : Arithmetic) (cong : Congruent)
    (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  viaHistories p (replacement arith cong) inv

end Q5Bounds.Frontend.SetProof.Row.MP
end
/-! # Transport through guarded decoder formulas -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

/-- A one-way conversion. The final application supplies size bounds
for both formulas, so the builder need not reduce any of the parser fields. -/
def Move (Γ : List (HF.Formula n)) (p q : HF.Formula n) (d : Nat) : Prop :=
  depth p ≤ 2000 → depth q ≤ 2000 → Pf Γ (p.imp q) d

namespace Move
variable {s t u : HF.Formula n}

theorem refl (p : HF.Formula n) : Move Γ p p 2 :=
  fun a b => Recognize.close a b (get List.mem_cons_self)

theorem arrow (x : Move Γ s p d) (y : Move Γ q t e) :
    Move Γ (p.imp q) (s.imp t) (max d e + 7) := by
  intro a b
  rw [depth] at a b
  have l := x (by omega) (by omega)
  have r := y (by omega) (by omega)
  have z := ap (extra s (extra (p.imp q) l)) (get (d:=0) List.mem_cons_self)
  have h : Pf (s :: p.imp q :: Γ) (p.imp q) 0 := get (.tail _ List.mem_cons_self)
  have k := ap (extra s (extra (p.imp q) r)) (ap h z)
  exact pad (Recognize.close (by rw [depth]; omega) (by rw [depth]; omega)
    (Recognize.close (by omega) (by omega) k)) (by omega)

theorem neg (x : Move Γ p q d) : Move Γ (q.imp .bot) (p.imp .bot) (max d 2 + 7) :=
  arrow x (refl _)

theorem both (x : Move Γ p q d) (y : Move Γ s t e) :
    Move Γ (andF p s) (andF q t) (max d e + 32) :=
  fun a b => pad ((neg (arrow x (neg y))) a b) (by omega)

theorem either (x : Move Γ p q d) (y : Move Γ s t e) :
    Move Γ (orF p s) (orF q t) (max d e + 20) :=
  fun a b => pad ((arrow (neg x) y) a b) (by omega)

theorem given (x : depth s ≤ 2000 → Move (s :: Γ) p q d) :
    Move Γ (andF s p) (andF s q) (d+80) := by
  intro a b
  have c : depth s ≤ 2000 := by rw [depth_and] at a; omega
  have l := Recognize.close c (by rw [depth]; rw [depth_and] at a b; omega)
    (x c (by rw [depth_and] at a; omega) (by rw [depth_and] at b; omega))
  have h : Pf (andF s p :: Γ) (andF s p) 0 := get List.mem_cons_self
  have u := h.left (fit (by omega))
  have v := h.right (fit (by omega))
  have r := u.andI (ap (ap (extra _ l) u) v) (fit (by omega))
  exact pad (Recognize.close a b r) (by omega)

theorem allAt {p q : HF.Formula (n+1)}
    (x : Move (Γ.map (rename Fin.succ)) p q d) :
    Move Γ (.all p) (.all q) (d+12) := by
  intro a b
  have h : Pf (.all p :: Γ) (.all p) 0 := get List.mem_cons_self
  have c := h.fresh.enlarge (max_le le_rfl (fit (by omega))) le_rfl
  have z := x (by rw [depth] at a; omega) (by rw [depth] at b; omega)
  have k := ap (extra (rename Fin.succ (.all p)) z) c
  exact pad (Recognize.close a b ((k.allI (Δ:=.all p :: Γ)).enlarge (max_le le_rfl (fit (by omega))) le_rfl))
    (by omega)

theorem someAt {p q : HF.Formula (n+1)}
    (x : Move (Γ.map (rename Fin.succ)) p q d) :
    Move Γ (ex p) (ex q) (d+40) :=
  fun a b => pad ((neg (allAt (neg x))) a b) (by omega)

end Move

end Q5Bounds.Frontend.SetProof.Row.MP
end
/-! # Congruence at each of the eight decoder alternatives -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong (Pf K ap get extra pad carry raise room fit bind)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {p q r : HF.Formula n} {U D g h a b c i j x s : Fin n}

open DecoderLookup (iffF iffDepth entryDepth)
open private Decoder.test from Q5Bounds.Q5.Lower.Frontend.SatisfactionLogic

theorem Move.widen (a : Move Γ p q d) (b : d ≤ e) : Move Γ p q e :=
  fun l r => pad (a l r) b

structure Access (Γ : List (HF.Formula n)) (g h i : Fin n) : Prop where
  val : Pf Γ (below g h i) 67100

structure Link (Γ : List (HF.Formula n)) (g h b : Fin n) : Prop where
  val : Pf Γ (same g h b) 67104

theorem Access.fresh (v : Access Γ g h i) :
    Access (Γ.map (rename Fin.succ)) g.succ h.succ i.succ := by
  have a := v.val.subst Fin.succ
  rw [belowMap] at a
  exact ⟨a⟩

theorem Link.fresh (v : Link Γ g h b) :
    Link (Γ.map (rename Fin.succ)) g.succ h.succ b.succ := by
  have a := v.val.subst Fin.succ
  rw [sameMap] at a
  exact ⟨a⟩

theorem Access.atKey (v : Access Γ g h i) (p : HF.Formula n)
    (m : Pf (p :: Γ) (.mem b i) 48) : Link (p :: Γ) g h b := by
  have t := (v.val.allE b).enlarge (max_le le_rfl
    (fit ((belowDepth g h i).le.trans (by decide)))) le_rfl
  rw [rename,rename,sameMap] at t
  exact ⟨pad (ap (extra p t) m) (by decide)⟩

theorem Link.atValue (v : Link Γ g h b) (x : Fin n) :
    Pf Γ (iffF (entry g b x) (entry h b x)) 67106 := by
  have z := (v.val.allE x).enlarge (max_le le_rfl
    (fit ((sameDepth g h b).le.trans (by decide)))) le_rfl
  simp only [iffF,Line.rename_and,rename,Order.renameEntry] at z
  exact z

theorem Link.out (v : Link Γ g h b) (x : Fin n) :
    Move Γ (entry g b x) (entry h b x) 67130 :=
  fun _ _ => (v.atValue x).left (fit (by simp only [depth_and,depth,entryDepth]; decide))

theorem Link.back (v : Link Γ g h b) (x : Fin n) :
    Move Γ (entry h b x) (entry g b x) 67130 :=
  fun _ _ => (v.atValue x).right (fit (by simp only [depth_and,depth,entryDepth]; decide))

theorem unary {k t u : HF.Formula (n+1)} (v : Access Γ g h i)
    (build : Link (andF (.mem 0 i.succ) k :: Γ.map (rename Fin.succ))
      g.succ h.succ 0 →
      Move (andF (.mem 0 i.succ) k :: Γ.map (rename Fin.succ)) t u 68000) :
    Move Γ (ex (andF (andF (.mem 0 i.succ) k) t))
      (ex (andF (andF (.mem 0 i.succ) k) u)) 68500 := by
  refine (Move.someAt (Move.given (d:=68000) ?_)).widen (by decide)
  intro z
  let w := andF (.mem 0 i.succ) k
  have t : Pf (w :: Γ.map (rename Fin.succ)) w 0 := get List.mem_cons_self
  exact build (v.fresh.atKey w (pad (t.left (fit (z.trans (by decide)))) (by decide)))

def bothKeys (i : Fin n) (k : HF.Formula (n+2)) :=
  andF (.mem 1 i.succ.succ) (andF (.mem 0 i.succ.succ) k)

theorem binary {k t u : HF.Formula (n+2)} (v : Access Γ g h i)
    (build : ∀ {Θ : List (HF.Formula (n+2))},
      Link Θ g.succ.succ h.succ.succ 1 → Link Θ g.succ.succ h.succ.succ 0 →
      Move Θ t u 68000) :
    Move Γ (ex (ex (andF (bothKeys i k) t))) (ex (ex (andF (bothKeys i k) u))) 68500 := by
  refine (Move.someAt (Move.someAt (Move.given (d:=68000) ?_))).widen (by decide)
  intro z
  let w := bothKeys i k
  have t : Pf (w :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)) w 0 := get List.mem_cons_self
  have s := fit (z.trans (by decide : 2000 ≤ 4000))
  have a := t.left s
  have b := t.right s
  have y := b.left (fit (by unfold bothKeys at z; rw [depth_and] at z; omega))
  exact build (v.fresh.fresh.atKey w (pad a (by decide))) (v.fresh.fresh.atKey w y)

private theorem eight {r b c d e j k l b' c' d' e' j' k' l' : HF.Formula n}
    (v : Move Γ b b' 68500) (w : Move Γ c c' 68500) (x : Move Γ d d' 68500)
    (y : Move Γ e e' 68500) (u : Move Γ j j' 68500)
    (z : Move Γ k k' 68500) (t : Move Γ l l' 68500) :
    Move Γ (andF p (orF r (orF b (orF c (orF d (orF e (orF j (orF k l))))))))
      (andF p (orF r (orF b' (orF c' (orF d' (orF e' (orF j' (orF k' l')))))))) 70000 :=
  (Move.both (Move.refl _) (Move.either (Move.refl _) (Move.either v (Move.either w
    (Move.either x (Move.either y (Move.either u (Move.either z t)))))))).widen (by decide)

theorem preserved (v : Access Γ g h i) (U D x : Fin n) :
    Move Γ (step U D g i x) (step U D h i x) 70000 := by
  rw [stepEq,stepEq]
  unfold Decoder.test
  apply eight
  · apply unary v
    intro u
    exact (Move.neg (u.back _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.both (u.out _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.either (u.out _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.arrow (u.back _) (w.out _)).widen (by decide)
  · apply binary v
    intro Θ u w
    exact (Move.both (Move.arrow (u.back _) (w.out _))
      (Move.arrow (w.back _) (u.out _))).widen (by decide)
  · apply unary v
    intro u
    exact (Move.allAt (Move.arrow (Move.refl _)
      (Move.allAt (Move.arrow (Move.refl _) (u.fresh.fresh.out 0))))).widen (by decide)
  · apply unary v
    intro u
    exact (Move.someAt (Move.both (Move.refl _)
      (Move.someAt (Move.both (Move.refl _) (u.fresh.fresh.out 0))))).widen (by decide)

theorem congruent : Congruent := by
  intro n Γ U D i g h x p a
  have m := preserved (g:=g) (h:=h) (i:=i) (Γ:=Γ) ⟨p⟩ U D x
  exact pad (ap (m ((stepDepth ..).le.trans (by decide))
    ((stepDepth ..).le.trans (by decide))) a) (by decide)

theorem mp (p : Needed) (arith : Arithmetic) (inv : Invert) :
    Children.D (.eq 5 3 :: Rejection.tableOf laws)
      (Recognize.twoChildren Recognize.site 10 9 7) Recognize.budget :=
  fromArithmetic p arith congruent inv

end Q5Bounds.Frontend.SetProof.Row.MP
end
