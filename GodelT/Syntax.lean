inductive Ty : Type
| nat   : Ty
| arrow : Ty → Ty → Ty
deriving DecidableEq
open Ty
infixr : 100 " ⇒' " => arrow

inductive Exp : Ty → Type
| var (name : String)  : (α : Ty) → Exp α
| K {α β : Ty}     : Exp (α ⇒' β ⇒' α)
| S {α β γ : Ty}   : Exp ((α ⇒' β ⇒' γ) ⇒' (α ⇒' β) ⇒' (α ⇒' γ))
| app {α β : Ty}   : Exp (α ⇒' β) → Exp α → Exp β
| zero             :  Exp nat
| succ             :  Exp (nat ⇒' nat)
| recN {a : Ty}    :  Exp (a ⇒' (nat ⇒' a ⇒' a) ⇒' nat ⇒' a)
deriving DecidableEq
open Exp
infixl : 100 " ⬝ " => app

inductive R : {α : Ty} → (Exp α) → (Exp α) → Type
| K     {α β : Ty}{x : Exp α} {y : Exp β}
        : R (K ⬝ x ⬝ y) (x)
| S     {α β γ: Ty}{x : Exp (γ ⇒' β ⇒' α)} {y : Exp (γ ⇒' β)} {z : Exp γ}
        : R (S ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z))
| app_f   {α β : Ty} {f f' : Exp (β ⇒' α)} {x : Exp β}
        : R (f) (f') → R (f ⬝ x) (f' ⬝ x)
| app_x   {α β : Ty} {f : Exp (β ⇒' α)} {x x' : Exp β}
        : R (x) (x') → R (f ⬝ x) (f ⬝ x')
| recN_zero {α : Ty} {e : Exp α} {f : Exp (nat ⇒' α ⇒' α)}
        : R (recN ⬝ e ⬝ f ⬝ zero) (e)
| recN_succ {α : Ty} {n : Exp nat} {e : Exp α} {f : Exp (nat ⇒' α ⇒' α)}
        : R (recN ⬝ e ⬝ f ⬝ (succ ⬝ n)) (f ⬝ n ⬝ (recN ⬝ e ⬝ f ⬝ n))
infixr : 100 " →β " => R
