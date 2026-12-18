import Q5Bounds.Q5.Lower.Frontend.Satisfaction

namespace Q5Bounds.Frontend.Source.Forcing
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (Holds two three rename holds_rename two_map three_map)
variable {V : Type} {m : V → V → Prop}

inductive Head (V : Type)
  | atom
  | neg (b : V)
  | and (b c : V)
  | or (b c : V)
  | imp (b c : V)
  | iff (b c : V)
  | all (b : V)
  | some (b : V)

/-- Parse tags 0–3 using `atomic`, and their truth using `value`.
`value` takes U, D, the code and the valuation. The one-step parse
relations take D, the code and the zero, one or two immediate children. -/
structure Decoder where
  atomic : HF.Formula 2
  value : HF.Formula 4
  neg : HF.Formula 3
  and : HF.Formula 4
  or : HF.Formula 4
  imp : HF.Formula 4
  iff : HF.Formula 4
  all : HF.Formula 3
  some : HF.Formula 3

namespace Decoder
variable (L : Decoder)

def four {X : Type} (a b c d : X) : Fin 4 → X := Fin.cases a (three b c d)

theorem four_map {X Y : Type} (f : X → Y) (a b c d : X) :
    f ∘ four a b c d = four (f a) (f b) (f c) (f d) :=
  funext (Fin.cases rfl fun i => congrFun (three_map f b c d) i)

def parses (m : V → V → Prop) (D a : V) : Head V → Prop
  | .atom => Holds m L.atomic (two D a)
  | .neg b => m b a ∧ Holds m L.neg (three D a b)
  | .and b c => m b a ∧ m c a ∧ Holds m L.and (four D a b c)
  | .or b c => m b a ∧ m c a ∧ Holds m L.or (four D a b c)
  | .imp b c => m b a ∧ m c a ∧ Holds m L.imp (four D a b c)
  | .iff b c => m b a ∧ m c a ∧ Holds m L.iff (four D a b c)
  | .all b => m b a ∧ Holds m L.all (three D a b)
  | .some b => m b a ∧ Holds m L.some (three D a b)

def denotes (m : V → V → Prop) (U D : V) (R : V → V → Prop) (a σ : V) : Head V → Prop
  | .atom => Holds m L.value (four U D a σ)
  | .neg b => ¬R b σ
  | .and b c => R b σ ∧ R c σ
  | .or b c => R b σ ∨ R c σ
  | .imp b c => R b σ → R c σ
  | .iff b c => R b σ ↔ R c σ
  | .all b => ∀ x, m x U → ∀ y, Ordered m x σ y → R b y
  | .some b => ∃ x, m x U ∧ ∃ y, Ordered m x σ y ∧ R b y

def step (m : V → V → Prop) (U D : V) (R : V → V → Prop) (a σ : V) : Prop :=
  m σ U ∧ ∃ t, L.parses m D a t ∧ L.denotes m U D R a σ t

private theorem some_head (P : Head V → Prop) : (∃ t, P t) ↔
      P .atom ∨
      (∃ b, P (.neg b)) ∨
      (∃ b c, P (.and b c)) ∨
      (∃ b c, P (.or b c)) ∨
      (∃ b c, P (.imp b c)) ∨
      (∃ b c, P (.iff b c)) ∨
      (∃ b, P (.all b)) ∨
      (∃ b, P (.some b)) := by
  constructor
  · rintro ⟨t,h⟩
    cases t with
    | atom => exact .inl h
    | neg b => right; left; exact ⟨b,h⟩
    | and b c => right; right; left; exact ⟨b,c,h⟩
    | or b c => right; right; right; left; exact ⟨b,c,h⟩
    | imp b c => right; right; right; right; left; exact ⟨b,c,h⟩
    | iff b c => right; right; right; right; right; left; exact ⟨b,c,h⟩
    | all b => right; right; right; right; right; right; left; exact ⟨b,h⟩
    | some b => right; right; right; right; right; right; right; exact ⟨b,h⟩
  · rintro (h | ⟨b,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,c,h⟩ | ⟨b,h⟩ | ⟨b,h⟩)
    · exact ⟨.atom,h⟩
    · exact ⟨.neg b,h⟩
    · exact ⟨.and b c,h⟩
    · exact ⟨.or b c,h⟩
    · exact ⟨.imp b c,h⟩
    · exact ⟨.iff b c,h⟩
    · exact ⟨.all b,h⟩
    · exact ⟨.some b,h⟩

private def test {n} (u d g a x : Fin n) : HF.Formula n :=
  andF (.mem x u)
      (orF (andF (rename (two d a) L.atomic) (rename (four u d a x) L.value))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.neg))
        (.imp (entry g.succ 0 x.succ) .bot)))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.and)))
        (andF (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.or)))
        (orF (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.imp)))
        (.imp (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)))))
      (orF (ex (ex (andF (andF (.mem 1 a.succ.succ) (andF (.mem 0 a.succ.succ)
        (rename (four d.succ.succ a.succ.succ 1 0) L.iff)))
        (andF (.imp (entry g.succ.succ 1 x.succ.succ) (entry g.succ.succ 0 x.succ.succ)) (.imp (entry g.succ.succ 0 x.succ.succ) (entry g.succ.succ 1 x.succ.succ))))))
      (orF (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.all))
        (.all (.imp (.mem 0 u.succ.succ) (.all (.imp (ordered 1 x.succ.succ.succ 0) (entry g.succ.succ.succ 2 0)))))))
      (ex (andF (andF (.mem 0 a.succ) (rename (three d.succ a.succ 0) L.some))
        (ex (andF (.mem 0 u.succ.succ) (ex (andF (ordered 1 x.succ.succ.succ 0) (entry g.succ.succ.succ 2 0))))))))))))))

private theorem spec {n} (u d g a x : Fin n) (ρ : Fin n → V) :
    Holds m (L.test u d g a x) ρ ↔ L.step m (ρ u) (ρ d) (Entry m (ρ g)) (ρ a) (ρ x) := by
  rw [step,some_head]
  simp only [test,eval_all,eval_ex,eval_mem,eval_ordered,eval_and,eval_or,eval_imp,eval_entry,
    holds_rename,two_map,three_map,four_map,Fin.cases_succ,Fin.cases_zero,
    parses,denotes,iff_iff_implies_and_implies]
  exact ⟨id,id⟩

def recursion (m : V → V → Prop) : SyntaxStep m where
  step := L.step m
  formula := L.test
  spec := L.spec
  small _ _ _ _ _ h := h.1
  congr U D R T a ih σ := by
    unfold step
    apply and_congr Iff.rfl
    apply exists_congr
    intro t
    apply and_congr_right
    intro parse
    cases t with
    | atom => exact Iff.rfl
    | neg b => simp only [denotes, ih b parse.1]
    | and b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | or b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | imp b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | iff b c => simp only [denotes, ih b parse.1, ih c parse.2.1]
    | all b => simp only [denotes, ih b parse.1]
    | some b => simp only [denotes, ih b parse.1]

end Decoder
end Q5Bounds.Frontend.Source.Forcing
