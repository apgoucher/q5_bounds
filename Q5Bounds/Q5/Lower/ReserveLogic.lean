import Q5Bounds.Q5.Lower.ReserveClauses

/-!
# Structural logic with finite reserves

Adapt the instructions from Compiler/Commands and Compiler/Substitution
to the grid cut rule. A proof runs with an open caller and the very frame
provided by the saved slot. Each reserve is a number of extra grid points.
-/

namespace Q5Bounds.Q5.Lower
open LaverWA0 MoveLive
open YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open Q5Bounds.FiniteTable (BinaryFamily)
open MoveEntryOwner (Obj Tuple)

section

variable {A : BinaryFamily} {m V : Nat} {X : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop}
    {Γ : List (Family X)} {S T : Family X} {L R : Nat} {p d : Op}

theorem Build.weaken (T : Family X) (h : Build Q C Γ S L p) :
    Build Q C (T :: Γ) S L (.shuffle [0] 2 p) := by
  intro x s E xs keep live paid ctx input
  obtain ⟨k,_,rfl,caller,tail⟩ := Frame.uncons input
  obtain ⟨v,vs,rfl,_,rest⟩ := Frame.uncons tail
  exact Checked.shuffle (ys := [k]) rfl
    (h x s E (k::vs) keep live paid ctx (.cons caller rest))

theorem useAt {n : Nat} (hit : Γ[n]? = some S) :
    Build Q C Γ S 0 (.call 0 [n+1]) := by
  intro x s E xs _ _ _ _ input
  obtain ⟨k,vs,rfl,caller,tail⟩ := Frame.uncons input
  have lookup : ∀ (Ts : List (Ty m)) (ws : List Cell), Frame E s Ts ws →
      ∀ j : Nat, Ts[j]? = some (S.run x) → ∃ v, ws[j]? = some v ∧ E s (S.run x) v := by
    intro Ts ws typed
    induction typed with
    | nil => simp
    | cons head _ ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst_vars
        exact ⟨_,rfl,head⟩
      | succ j => exact ih j hj
  obtain ⟨v,hv,ref⟩ := lookup _ _ tail n (by simp [hit])
  refine Checked.call (args := [v]) rfl ?_ caller (.ret ref)
  simp [fetch,hv]

theorem impE (wide : (S.arr T).rank + 1 ≤ V)
    (fn : Build Q C Γ (S.arr T) L p) (arg : Build Q C Γ S R d) :
    Build Q C Γ T (cutCost L (cutCost R 0)) (twoCuts Γ.length p d (.call 1 [0,2])) := by
  have low : S.rank + 1 ≤ V := by
    change max S.rank (T.rank+1)+1+1 ≤ V at wide
    omega
  refine bind wide (fn.weaken T.kont) (bind low ((arg.weaken T.kont).weaken _) ?_)
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,ref,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,f,r⟩ := Frame.uncons g
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons r
  exact Checked.call rfl rfl f (.imp ref k)

theorem andI (wide : (S.pair T).rank + 1 ≤ V)
    (left : Build Q C Γ S L p) (right : Build Q C Γ T R d) :
    Build Q C Γ (S.pair T) (cutCost L (cutCost R 0))
      (twoCuts Γ.length p d (.shuffle [1,0] 2 (.join (.call 1 [0])))) := by
  change max S.rank T.rank + 1 ≤ V at wide
  let k := (S.pair T).kont
  refine bind (S := S) (by omega) (left.weaken k)
    (bind (S := T) (by omega) ((right.weaken k).weaken S) ?_)
  intro x s E xs _ _ _ _ frame
  obtain ⟨v,_,rfl,hv,g⟩ := Frame.uncons frame
  obtain ⟨u,_,rfl,hu,r⟩ := Frame.uncons g
  obtain ⟨c,vs,rfl,caller,_⟩ := Frame.uncons r
  refine Checked.shuffle (ys := [u,v]) rfl (Checked.join (xs := c::vs) hu hv ?_)
  intro G _ old proof
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret proof)

theorem andL (wide : (S.pair T).rank + 1 ≤ V) (both : Build Q C Γ (S.pair T) L p) :
    Build Q C Γ S (cutCost L 0) (bindCode (Γ.length+1) (skip p) (.fields (.call 2 [0]))) := by
  refine bind wide (both.weaken S.kont) ?_
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,pr,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons g
  refine Checked.fields pr ?_
  intro G _ old _ _ h _
  exact Checked.call rfl rfl (old _ _ _ k) (.ret h)

theorem andR (wide : (S.pair T).rank + 1 ≤ V) (both : Build Q C Γ (S.pair T) L p) :
    Build Q C Γ T (cutCost L 0) (bindCode (Γ.length+1) (skip p) (.fields (.call 2 [1]))) := by
  refine bind wide (both.weaken T.kont) ?_
  intro x s E xs _ _ _ _ frame
  obtain ⟨_,_,rfl,pr,g⟩ := Frame.uncons frame
  obtain ⟨_,_,rfl,k,_⟩ := Frame.uncons g
  refine Checked.fields pr ?_
  intro G _ old _ _ _ h
  exact Checked.call rfl rfl (old _ _ _ k) (.ret h)

/-- A negative proof is precisely a saved body expecting a positive
argument. Classical elimination reuses the supplied result slot. -/
theorem negI (wide : S.rank + 1 ≤ V) (child : Command Q C (S :: Γ) L p) :
    Build Q C Γ S.kont (cutCost 0 L)
      (.alloc (skip p) (List.range (Γ.length+1)) (.call 1 [0])) := by
  refine saveBody (S := S.kont) (Γ := S.kont.kont :: Γ) wide (fun _ => trivial) ?_ ?_
  · intro x s E xs keep live paid ctx frame args input
    obtain ⟨_,vs,rfl,_,rest⟩ := Frame.uncons frame
    change Supply E s (.kont (S.run x)) args at input
    cases input with
    | @ret _ v ref =>
      exact Checked.shuffle (ys := [v]) rfl
        (child x s E (v::vs) keep live paid ctx (.cons ref rest))
  · intro x s E xs _ _ _ _ frame
    obtain ⟨_,_,rfl,fn,tail⟩ := Frame.uncons frame
    obtain ⟨_,_,rfl,caller,_⟩ := Frame.uncons tail
    exact Checked.call rfl rfl caller (.ret fn)

end

section

variable {A : BinaryFamily} {m V : Nat} {X Y : Space A m}
    {C : Context X V} {Q : Obj m → Obj m → Prop} {Γ : List (Family X)}
    {B F : Ctx} {L R : Nat} {d e : Op}

variable {i : Kind} {p : Formula language (i::B) F}
    {β : Sub X (tupleSpace A m B)} {σ : Sub X (tupleSpace A m F)}

/-- Save one universal body with its numerical, raw or class argument
formal. The call drops the captured result continuation and keeps the
fresh one supplied by the actual specialisation. -/
theorem allI (wide : formulaRank p + 2 ≤ V)
    (body : Build Q (C.reindex (.fst X (valueSpace A m i)))
      (Γ.map fun z => z.reindex (.fst X (valueSpace A m i))) (Family.bound i p β σ) L d) :
    Build Q C Γ (Family.all i p β σ) (cutCost 0 L)
      (.alloc (.shuffle [0] 2 d) (List.range (Γ.length + 1)) (.call 1 [0])) := by
  refine saveBody (S := Family.all i p β σ) wide (fun _ => trivial) ?_ ?_
  · intro x s E vs keep live paid book frame args inputs
    obtain ⟨k,rest,rfl,_,old⟩ := frame.uncons
    change Supply E s (.all i p (β.run x) (σ.run x)) args at inputs
    obtain ⟨y,f,rfl,good,caller⟩ := inputs.universal
    have restored : Frame E s
        (types (X := X.prod (valueSpace A m i)) (x,y)
          (Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))) rest := by
      erw [types_reindex]
      exact old
    refine Checked.shuffle (ys := [f]) rfl ?_
    exact body (x,y) s E (f :: rest) keep ⟨live,good⟩ paid book (.cons caller restored)
  · intro x s E vs _ _ _ _ frame
    obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
    obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
    exact Checked.call rfl rfl caller (.ret proof)

/-- Ask for the live argument computed by the current assignment after
the left producer returns. -/
theorem allE (wide : formulaRank p + 3 ≤ V) (a : Sub X (valueSpace A m i))
    (left : Build Q C ((Family.instanceAt i p β σ a).kont :: Γ)
      (Family.all i p β σ) L d) :
    Build Q C Γ (Family.instanceAt i p β σ a) (cutCost L 0)
      (.alloc (.call 0 [1]) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.all i p β σ) wide left ?_
  intro x s E vs _ live _ _ frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  exact Checked.call rfl rfl proof (.spec (a.run x) (a.live live) caller)

/-- Pair the witness with its actual proof and pass the new cell to
the continuation already captured by bind. -/
theorem existsI (wide : formulaRank p + 1 ≤ V) (a : Sub X (valueSpace A m i))
    (left : Build Q C ((Family.someValue i p β σ).kont :: Γ)
      (Family.instanceAt i p β σ a) L d) :
    Build Q C Γ (Family.someValue i p β σ) (cutCost L 0)
      (.alloc (.wrap (.call 1 [0])) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.instanceAt i p β σ a) wide left ?_
  intro x s E vs _ live _ _ frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,_,rfl,caller,_⟩ := tail.uncons
  refine Checked.wrap (p := p) (β := β.run x) (σ := σ.run x) (a.run x)
    (a.live live) proof ?_
  intro G _ old witness
  exact Checked.call rfl rfl (old _ _ _ caller) (.ret witness)

/-- Opening the actual witness provides the extended assignment and
evidence together. The child sees the result caller before the new
hypothesis, exactly as required by the open judgment. -/
theorem existsE {T : Family X} (wide : max (sortRank i) (formulaRank p) + 1 ≤ V)
    (left : Build Q C (T.kont :: Γ) (Family.someValue i p β σ) L d)
    (body : Build Q (C.reindex (.fst X (valueSpace A m i)))
      (Family.bound i p β σ :: Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))
      (T.reindex (.fst X (valueSpace A m i))) R e) :
    Build Q C Γ T (cutCost L R)
      (.alloc (.openWitness (.shuffle [1,0] 2 e)) (List.range (Γ.length + 1)) d) := by
  refine bind (S := Family.someValue i p β σ) wide left ?_
  intro x s E vs _ live paid book frame
  obtain ⟨v,_,rfl,proof,tail⟩ := frame.uncons
  obtain ⟨k,rest,rfl,caller,outer⟩ := tail.uncons
  refine Checked.openWitness (p := p) (β := β.run x) (σ := σ.run x) proof ?_
  intro G keep old y w good arg
  have restored : Frame G s
      (types (X := X.prod (valueSpace A m i)) (x,y)
        (Γ.map fun z => z.reindex (.fst X (valueSpace A m i)))) rest := by
    erw [types_reindex]
    exact outer.mono old
  refine Checked.shuffle (ys := [k,w]) rfl ?_
  exact body (x,y) s G (k :: w :: rest) keep ⟨live,good⟩ paid book
    (.cons (old _ _ _ caller) (.cons arg restored))

end

section
open MoveLive.Source
local notation "tab" => Q5Bounds.tables

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {m V L R : Nat}
  {p q : Form F} {d e : Op}

theorem hypothesis {n : Nat} (h : Γ[n]? = some p) :
    Scoped K Γ p m V 0 (.call 0 [n+1]) := by
  exact useAt (by simp [stack,h])

theorem arrowOut (wide : formulaRank (.imp p q)+1 ≤ V)
    (fn : Scoped K Γ (.imp p q) m V L d)
    (arg : Scoped K Γ p m V R e) :
    Scoped K Γ q m V (cutCost L (cutCost R 0))
      (twoCuts Γ.length d e (.call 1 [0,2])) := by
  have out := impE (S := atForm m p) (T := atForm m q) (Γ := stack m Γ)
    (C := declarations.context K m V) wide fn arg
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  exact out

theorem pairIn (wide : formulaRank (.conj p q)+1 ≤ V)
    (left : Scoped K Γ p m V L d) (right : Scoped K Γ q m V R e) :
    Scoped K Γ (.conj p q) m V (cutCost L (cutCost R 0))
      (twoCuts Γ.length d e (.shuffle [1,0] 2 (.join (.call 1 [0])))) := by
  have out := andI (S := atForm m p) (T := atForm m q) wide left right
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  exact out

theorem pairOut (wide : formulaRank (.conj p q)+1 ≤ V)
    (both : Scoped K Γ (.conj p q) m V L d) :
    Scoped K Γ p m V (cutCost L 0) (bindCode (Γ.length+1) (skip d) (.fields (.call 2 [0]))) ∧
    Scoped K Γ q m V (cutCost L 0) (bindCode (Γ.length+1) (skip d) (.fields (.call 2 [1]))) := by
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  exact ⟨andL (S := atForm m p) (T := atForm m q) wide both,
    andR (S := atForm m p) (T := atForm m q) wide both⟩

theorem iffPair : Scoped K Γ (.iff p q) m V L d ↔
    Scoped K Γ ((p.imp q).conj (q.imp p)) m V L d := Iff.rfl

variable {i : Kind} {a : Form (i::F)}

/-- The new live argument and the captured book meet in the very
frame chosen by the caller. -/
theorem universalIn (wide : formulaRank a.abstractFreeTop + 2 ≤ V)
    (producer : Scoped (liftBook i K) (liftHyps i Γ) a m V L d) :
    Scoped K Γ (a.forallFreeTop i) m V (cutCost 0 L)
      (.alloc (.shuffle [0] 2 d) (List.range (Γ.length + 1)) (.call 1 [0])) := by
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply allI (p := a.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := declarations.context K m V) wide
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  change Frame E s (types (X := (space m F).prod (valueSpace tab m i)) (x,y)
    ((stack m Γ).map fun z => z.reindex (.fst _ _))) rest at old
  erw [types_reindex (stack m Γ) (.fst (space m F) (valueSpace tab m i)) (x,y)] at old
  obtain ⟨book,_⟩ := declarations_lift (K := K) (x := x) y live good ctx
  exact producer (cons y x) s E (k::rest) keep
    (extendLive (s := s) (x := x) live good) money book
    (.cons (keep.convert caller (.kont (read_abstract tab a (empty m) x y)))
      (liftFrame (Γ := Γ) keep x y old))

theorem universalOut (wide : formulaRank a.abstractFreeTop + 3 ≤ V)
    (producer : Scoped K Γ (a.forallFreeTop i) m V L d)
    (u : Expr F i) (ok : valueTerm u = true) :
    Scoped K Γ (a.instantiateFreeTop u) m V (cutCost L 0)
      (.alloc (.call 0 [1]) (List.range (Γ.length + 1)) (skip d)) := by
  let S := Family.instanceAt i a.abstractFreeTop (base m F) (ident m F) (arg m u ok)
  have out := allE (p := a.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := declarations.context K m V) wide (arg m u ok)
    ((producer).weaken S.kont)
  rw [show (stack m Γ).length = Γ.length from List.length_map _] at out
  intro x s E vs keep live money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  have converted := keep.convert caller (.kont (read_instance tab a (empty m) x u ok))
  have b := keep.convert converted (.kont (read_abstract tab a (empty m) x ((arg m u ok).run x)).symm)
  exact out x s E (k::rest) keep live money ctx (.cons b old)

theorem witnessIn (wide : formulaRank a.abstractFreeTop + 1 ≤ V)
    (u : Expr F i) (ok : valueTerm u = true)
    (producer : Scoped K Γ (a.instantiateFreeTop u) m V L d) :
    Scoped K Γ (a.existsFreeTop i) m V (cutCost L 0)
      (.alloc (.wrap (.call 1 [0])) (List.range (Γ.length + 1)) (skip d)) := by
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply existsI (p := a.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := declarations.context K m V) wide (arg m u ok)
  apply Build.weaken
  intro x s E vs keep live money ctx frame
  obtain ⟨k,rest,rfl,caller,old⟩ := frame.uncons
  have converted := keep.convert caller (.kont (read_abstract tab a (empty m) x ((arg m u ok).run x)))
  have b := keep.convert converted (.kont (read_instance tab a (empty m) x u ok).symm)
  exact producer x s E (k::rest) keep live money ctx (.cons b old)

theorem witnessOut (wide : max (sortRank i) (formulaRank a.abstractFreeTop) + 1 ≤ V)
    (producer : Scoped K Γ (a.existsFreeTop i) m V L d)
    (body : Scoped (liftBook i K) (a :: liftHyps i Γ) (q.weakenFree i) m V R e) :
    Scoped K Γ q m V (cutCost L R)
      (.alloc (.openWitness (.shuffle [1,0] 2 e)) (List.range (Γ.length + 1)) (skip d)) := by
  rw [← show (stack m Γ).length = Γ.length from List.length_map _]
  apply existsE (p := a.abstractFreeTop) (β := base m F) (σ := ident m F)
    (Γ := stack m Γ) (C := declarations.context K m V) (T := atForm m q) wide
    ((producer).weaken _)
  rintro ⟨x,y⟩ s E vs keep ⟨live,good⟩ money ctx frame
  obtain ⟨k,tail,rfl,caller,both⟩ := frame.uncons
  obtain ⟨v,rest,rfl,value,old⟩ := both.uncons
  change Frame E s (types (X := (space m F).prod (valueSpace tab m i)) (x,y)
    ((stack m Γ).map fun z => z.reindex (.fst _ _))) rest at old
  erw [types_reindex (stack m Γ) (.fst (space m F) (valueSpace tab m i)) (x,y)] at old
  obtain ⟨book,_⟩ := declarations_lift (K := K) (x := x) y live good ctx
  exact body (cons y x) s E (k::v::rest) keep
    (extendLive (s := s) (x := x) live good) money book
    (.cons (keep.convert caller (.kont (read_lift tab q (empty m) x y).symm))
      (.cons (keep.convert value (read_abstract tab a (empty m) x y))
        (liftFrame (Γ := Γ) keep x y old)))

end
end Q5Bounds.Q5.Lower
