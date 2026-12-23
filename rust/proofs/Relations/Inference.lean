import Relations.Contract

/-! A rule is a finite list of premises. A premise can inspect the
inherited attributes, pass synthesized attributes to the next premise,
or require another nonterminal. A derivation is a finite proof tree.
Only the grammar assigns meaning to nonterminals. In particular there
is no evaluator for recursive rules and no limit on the height of a
derivation in this definition. -/

namespace RustM3.Grammar

inductive Conclusion (σ α : Type) where
  | endOf (state : σ) (value : α)
  | halted (state : σ)

inductive Premises (σ : Type) (N : Type → Type 1) (α : Type) : Type 1 where
  | result (a : α)
  | halt
  | excluded
  | inspect (thenDo : σ → Premises σ N α)
  | pass (s : σ) (thenDo : Premises σ N α)
  | need {β : Type} (symbol : N β) (thenDo : β → Premises σ N α)

variable {σ α β γ : Type} {N : Type → Type 1}

abbrev Rules (σ : Type) (N : Type → Type 1) := ∀ {α}, N α → Premises σ N α

def join (f : α → Premises σ N β) : Premises σ N α → Premises σ N β
  | .result a => f a
  | .halt => .halt
  | .excluded => .excluded
  | .inspect k => .inspect (fun s => join f (k s))
  | .pass s k => .pass s (join f k)
  | .need n k => .need n (fun a => join f (k a))

instance : Pure (Premises σ N) := ⟨.result⟩
instance : Bind (Premises σ N) := ⟨fun p f => join f p⟩

def part (n : N α) : Premises σ N α := .need n .result

def see : Premises σ N σ := .inspect .result

def give (s : σ) : Premises σ N Unit := .pass s (.result ())

inductive Derives (g : Rules σ N) :
    {α : Type} → Premises σ N α → σ → Conclusion σ α → Prop where
  | value {α : Type} (s : σ) (a : α) : Derives g (.result a) s (.endOf s a)
  | stop {α : Type} (s : σ) : Derives g (.halt : Premises σ N α) s (.halted s)
  | view {α : Type} {k : σ → Premises σ N α} {s z} :
    Derives g (k s) s z → Derives g (.inspect k) s z
  | pass {α : Type} {s t z} {k : Premises σ N α} :
    Derives g k t z → Derives g (.pass t k) s z
  | use {α β : Type} {n : N β} {k : β → Premises σ N α} {s t z x} :
    Derives g (g n) s (.endOf t x) → Derives g (k x) t z → Derives g (.need n k) s z
  | blocked {α β : Type} {n : N β} {k : β → Premises σ N α} {s t} :
    Derives g (g n) s (.halted t) → Derives g (.need n k) s (.halted t)

end RustM3.Grammar
