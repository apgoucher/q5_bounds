import Q5Bounds.Q5.Lower.GridImage

/-! # Diagonal iteration at finite types

A level-zero argument is a natural number. A level-(i+1) argument
is an endomorphism of level i. Diagonalisation reads the final natural
argument only after all the higher arguments have been supplied. -/
namespace Q5Bounds.Q5.Lower.Hierarchy
open FiniteTable

def Obj : Nat → Type
  | 0 => Nat
  | i+1 => Obj i → Obj i

def diag : (i : Nat) → (Nat → Obj (i+1)) → Obj (i+1)
  | 0, e => fun x => e x x
  | i+1, e => fun a => diag i (fun n => e n a)

def step (i : Nat) : Obj (i+2) := fun f =>
  diag i (fun n => (f : Obj i → Obj i)^[n+1])

def cascade : (i : Nat) → Obj (i+2) → Nat → Nat
  | 0, f => f Nat.succ
  | i+1, f => cascade i (f (step i))

def level (i x : Nat) := cascade i (step i) x

variable {A : BinaryFamily} {m : Nat}

def Fix (A : BinaryFamily) (m f : Nat) :=
  act A m f 0 = 0 ∧ act A m f 1 = 1

/-- At every future image the function accepts any input at the
designated coordinate and supplies its output below the given bound. -/
def Good (A : BinaryFamily) (m : Nat) : (i : Nat) → Obj i → (Nat → Nat) → Nat → Prop
  | 0, x, _, d => Nat.lt x d ∧ Nat.lt x m
  | i+1, F, γ, d =>
    ∀ f, Fix A m f → act A m f d < m → ∀ a,
      Good A m i a (act A m f ∘ γ) (act A m f (γ i)) →
      Good A m i (F a) (act A m f ∘ γ) (act A m f d)
variable {i d u f : Nat} {γ δ : Nat → Nat} {a : Obj i}

theorem Fix.comp {e : Nat} (h : Fix A m f) (g : Fix A m e) : Fix A m ((A m).comp f e) := by
  unfold Fix
  rw [act_composition, act_composition, g.1,g.2]
  exact h

theorem Good.widen (h : Good A m i a γ d) (le : d ≤ u) : Good A m i a γ u := by
  induction i generalizing γ d u with
  | zero =>
    rw [Good] at h ⊢
    exact ⟨Nat.lt_of_lt_of_le h.1 le,h.2⟩
  | succ i ih =>
    rw [Good] at h ⊢
    intro e p hu b hb
    have he := act_mono A m e le
    exact ih (h e p (he.trans_lt hu) b hb) he

theorem Good.agree (h : Good A m i a γ d) (same : ∀ t, t < i → γ t = δ t) :
    Good A m i a δ d := by
  induction i generalizing γ δ d with
  | zero => rwa [Good] at h ⊢
  | succ i ih =>
    rw [Good] at h ⊢
    intro e p hu b hb
    rw [← same i (by omega)] at hb
    have eq (t) (lt : t < i) : (act A m e ∘ γ) t = (act A m e ∘ δ) t :=
      congrArg _ (same t (by omega))
    exact ih (h e p hu b (ih hb fun t ht => (eq t ht).symm)) eq

theorem Good.map (h : Good A m i a γ d) (p : Fix A m f) :
    Good A m i a (act A m f ∘ γ) (act A m f d) := by
  cases i with
  | zero =>
    rw [Good] at h ⊢
    by_cases hd : d ≤ m
    · exact ⟨Nat.lt_of_lt_of_le h.1 (le_act A m f d hd),h.2⟩
    exact ⟨Nat.lt_of_lt_of_le h.2 ((le_act A m f m le_rfl).trans (act_mono A m f (by omega))),h.2⟩
  | succ i =>
    rw [Good] at h ⊢
    intro e q hu
    have run := h _ (q.comp p)
    have eq : act A m ((A m).comp e f) = act A m e ∘ act A m f :=
      funext (act_composition A m e f)
    rw [eq] at run
    exact run hu

theorem Good.enter {F : Obj (i+1)} (h : Good A m (i+1) F γ d)
    (low : 1 < m) (live : d < m) (inRange : ∀ j, j ≤ i → γ j < m)
    (arg : Good A m i a γ (γ i)) : Good A m i (F a) γ d := by
  have id0 (x) (p : x < m) : act A m 0 x = x :=
    fixes_below_signature A m 0 x (by rw [signature_zero]; exact p)
  have eq (t) (ht : t < i) : (act A m 0 ∘ γ) t = γ t := id0 _ (inRange t ht.le)
  rw [Good] at h
  have run := h 0 ⟨id0 0 (by omega),id0 1 low⟩
  rw [id0 d live,id0 _ (inRange i le_rfl)] at run
  exact (run live a (arg.agree fun t ht => (eq t ht).symm)).agree eq

/-- Select the index at the last application. All earlier arguments
travel by the composite action and keep their original types. -/
theorem Good.diagonal {E : Nat → Obj (i+1)} (low : 1 < m)
    (head : ∀ k, k ≤ i → γ k ≤ d)
    (h : ∀ e, Fix A m e → act A m e d < m → ∀ n, n < act A m e (γ 0) →
      Good A m (i+1) (E n) (act A m e ∘ γ) (act A m e d)) :
    Good A m (i+1) (diag i E) γ d := by
  induction i generalizing γ d with
  | zero =>
    rw [Good]
    intro e p live n arg
    rw [Good] at arg
    have known := h e p live n arg.1
    exact known.enter low live (fun j hj => (act_mono A m e (head j hj)).trans_lt live) (by rw [Good]; exact arg)
  | succ i ih =>
    rw [Good]
    intro e p live b arg
    rw [diag]
    apply ih (fun j hj => act_mono A m e (head j (by omega)))
    intro f q live' n hn
    have comp : act A m ((A m).comp f e) = act A m f ∘ act A m e :=
      funext (act_composition A m f e)
    have known := h _ (q.comp p) (by rw [comp]; exact live') n (by rw [comp]; exact hn)
    rw [comp] at known
    exact known.enter low live'
      (fun j hj => (act_mono A m f (act_mono A m e (head j hj))).trans_lt live')
      (arg.map q)

/-- Each link calls the same endomorphism. The lower coordinates used
by the argument stay fixed. The link's owner sends the input coordinate
at least to the current position and the stored output below the next. -/
theorem Good.along {F : Obj (i+1)} {r t b z : Nat}
    (h : Good A m (i+1) F γ d) (line : Lined A m r t b z)
    (lo : 1 < r) (fixed : ∀ j, j < i → γ j < r) (root : r ≤ γ i)
    (before : d ≤ b) (arg : Good A m i a γ b) {n : Nat} (steps : n ≤ t) :
    Good A m i ((F : Obj i → Obj i)^[n] a) γ z := by
  induction line generalizing a n with
  | nil =>
    obtain rfl : n = 0 := by omega
    exact arg
  | @cons t b c z e sig rb bc lt tail ih =>
    cases n with
    | zero => exact arg.widen (lt.le.trans tail.endpoints.1)
    | succ n =>
      have p : Fix A m e :=
        ⟨fixes_below_signature A m e 0 (by omega),fixes_below_signature A m e 1 (by omega)⟩
      have same (j) (hj : j < i) : (act A m e ∘ γ) j = γ j :=
        fixes_below_signature A m e _ (by rw [sig]; exact fixed j hj)
      have input : b ≤ act A m e (γ i) := rb.symm.le.trans (act_mono A m e root)
      have output := (act_mono A m e before).trans bc.le
      have live := output.trans_lt (tail.endpoints.1.trans_lt tail.endpoints.2)
      have body := h
      rw [Good] at body
      have next := body e p live a ((arg.widen input).agree fun j hj => (same j hj).symm)
      exact ih (before.trans lt.le) ((next.agree same).widen output) (by omega)

end Q5Bounds.Q5.Lower.Hierarchy
