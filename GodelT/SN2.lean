import GodelT.Measure

inductive fully_app : Exp α → Prop
| var (n : String) (α : Ty)              : fully_app (.var n α)
| K {α β : Ty}{x : Exp α} {y : Exp β} : fully_app (.K ⬝ x ⬝ y)
| S {α β γ: Ty}{x : Exp (γ ⇒' β ⇒' α)} {y : Exp (γ ⇒' β)} {z : Exp γ}
                                      : fully_app (.S ⬝ x ⬝ y ⬝ z)
| recN {α : Ty} {n : Exp .nat} {e : Exp α} {f : Exp (.nat ⇒' α ⇒' α)}
        : fully_app (.recN ⬝ e ⬝ f ⬝ n)
| app_x {α : Ty} {f : Exp (β ⇒' α)} {x : Exp β}
                                      : fully_app (f) → fully_app (f ⬝ x)

theorem SN_R : (x →β y) → Nonempty (SN x) → Nonempty (SN y) :=
  by
  intro x_R_y SN_x
  rcases SN_x with ⟨SN_x⟩ ; rcases SN_x with ⟨SN_x⟩
  apply Nonempty.intro ?_
  exact SN_x y x_R_y

theorem SN_invR  {x : Exp α}: ((y : Exp α) → (x →β y) → Nonempty (SN y)) → Nonempty (SN x) :=
  by
  intro SN_x
  apply Nonempty.intro
  constructor
  intro y x_R_y
  exact Classical.choice $ SN_x y x_R_y

theorem SN_inv_appx {f :  Exp (α ⇒' β)} {x : Exp α} : Nonempty (SN (f ⬝ x)) → Nonempty (SN x) :=
  by
  generalize eq : f⬝x = fx
  intro SN_fx ; revert eq x f
  rcases SN_fx with ⟨SN_fx⟩
  induction SN_fx ; clear fx
  rename_i fx SN_fx fx_IH
  intro f x eq
  subst eq
  constructor ; constructor
  intro x' x_R_x'
  exact Classical.choice $ @fx_IH (f ⬝ x') (R.app_x x_R_x') f x' rfl

theorem SN_inv_appf {f :  Exp (α ⇒' β)} {x : Exp α} : Nonempty (SN (f ⬝ x)) → Nonempty (SN f) :=
  by
  generalize eq : f⬝x = fx
  intro SN_fx ; revert eq x f
  rcases SN_fx with ⟨SN_fx⟩
  induction SN_fx ; clear fx
  rename_i fx SN_fx fx_IH
  intro f x eq
  subst eq
  constructor ; constructor
  intro f' f_R_f'
  exact Classical.choice $ @fx_IH (f' ⬝ x) (R.app_f f_R_f') f' x rfl


def Red (e : Exp α) : Prop :=
  match α,e with
  | Ty.nat,       n => Nonempty (SN n)
  | Ty.arrow α β, f => Nonempty (SN f) ∧ ∀ x, Red x → Red (f ⬝ x)

theorem Red_SN (x : Exp α) : (Red x) → Nonempty (SN x) :=
  by
  induction α
  · unfold Red
    apply id
  · unfold Red
    intro h ; rcases h with ⟨SN_x, right⟩ ; clear right
    assumption

theorem Red_R (x y : Exp α) : (x →β y) → Red x → Red y :=
  by
  revert y x
  induction α
  · unfold Red
    apply SN_R
  · rename_i α β α_IH β_IH
    intro f f' f_R_f' Red_f
    apply And.intro
    · have SN_f :=  Red_SN f Red_f
      exact SN_R f_R_f' SN_f
    · intro x Red_x
      rcases Red_f with ⟨left, Red_f⟩ ; clear left
      specialize β_IH (f ⬝ x) (f' ⬝ x) (R.app_f f_R_f') (Red_f x Red_x)
      assumption

theorem Red_invR (x : Exp α) (fullyapp_x : fully_app x) : (∀ y, (x →β y) → Red y) → Red x :=
  by
  revert x
  induction α
  · simp [Red]
    exact fun x fullyapp_x a => SN_invR a
  · rename_i α β α_IH β_IH
    intro f fullyapp_f f_h
    apply And.intro
    · constructor ; constructor
      intro f' f_R_f'
      exact Classical.choice $ Red_SN f' (f_h f' f_R_f')
    · intro x Red_x
      have SN_x := Classical.choice (Red_SN x Red_x)
      induction SN_x
      clear x ; rename_i x SN_x x_IH
      apply β_IH
      exact fully_app.app_x fullyapp_f
      intro e fx_R_e
      cases fx_R_e
      · cases fullyapp_f ; rename_i fullyapp_K
        cases fullyapp_K
      · cases fullyapp_f ; rename_i β' y' x' fullyapp_Sx'
        cases fullyapp_Sx'
        rename_i fullyapp_S
        cases fullyapp_S
      · rename_i f' f_R_f'
        specialize f_h f' f_R_f'
        rcases f_h with ⟨left, Red_f'⟩ ; clear left
        exact Red_f' x Red_x
      · rename_i x' x_R_x'
        apply x_IH
        · exact x_R_x'
        · exact Red_R x x' x_R_x' Red_x
      · rename_i f; cases fullyapp_f
        rename_i fullyapp ; cases fullyapp
        rename_i fullyapp ; cases fullyapp
      · rename_i n z f; cases fullyapp_f
        rename_i fullyapp ; cases fullyapp
        rename_i fullyapp ; cases fullyapp

theorem Red_invSucc : Red (.succ ⬝ n) → Red n :=
  by
  simp [Red]
  apply SN_inv_appx


theorem Red_recN_z_f_n {z : Exp α} {f : Exp (.nat ⇒' α ⇒' α)} {n : Exp .nat} :
  SN z → SN f → (SN_n : SN n) →
  Acc Nat_lex ((v SN_n).length, num_succ n) →
  Red z → Red f → Red (.recN ⬝ z ⬝ f ⬝ n) :=
  by
  intro SN_z ; revert n f
  induction SN_z ; clear z ; rename_i z SN_z z_IH ; clear SN_z
  intro f n SN_f ; revert n ; revert z_IH z
  induction SN_f ; clear f ; rename_i f SN_f f_IH ; clear SN_f
  intro z z_IH n SN_n Acc_pt
  generalize eq : ((v SN_n).length, num_succ n) = pt at Acc_pt; revert eq SN_n n
  induction Acc_pt ; clear pt ; rename_i pt Acc_pt pt_IH

  intro n SN_n eq Red_z Red_f ; subst eq
  apply Red_invR
  apply fully_app.recN
  intro e recNzfn_R_e
  cases recNzfn_R_e
  · rename_i e recNzf_R_e ; cases recNzf_R_e
    · rename_i e recNz_R_e ; cases recNz_R_e
      · rename_i e absurd ; cases absurd
      · rename_i z' z_R_z'
        refine z_IH z' z_R_z' (Classical.choice $ Red_SN f Red_f) SN_n lex_wellfounded (Red_R z z' z_R_z' Red_z) Red_f
    · rename_i f' f_R_f'
      refine f_IH f' f_R_f' z_IH SN_n lex_wellfounded Red_z (Red_R f f' f_R_f' Red_f)
  · rename_i n' n_R_n'
    rcases SN_n with ⟨SN_n⟩
    specialize pt_IH ((v $ SN_n n' n_R_n').length, num_succ n')
    apply @pt_IH ?_ n' (SN_n n' n_R_n') rfl Red_z Red_f
    apply Prod.Lex.left
    exact step_len_v SN_n n_R_n'
  · assumption
  · rename_i n
    suffices suffice : Red (Exp.recN ⬝ z ⬝ f ⬝ n) from
      by
      have Red_n : Red n := by simp [Red] ; exact SN_inv_appx $ Nonempty.intro SN_n
      rcases Red_f with ⟨left, Red_f⟩ ; clear left
      specialize Red_f n Red_n
      rcases Red_f with ⟨left, Red_f⟩ ; clear left
      specialize Red_f (Exp.recN ⬝ z ⬝ f ⬝ n) suffice
      assumption
    specialize pt_IH ((v (Classical.choice $ SN_inv_appx$ .intro SN_n)).length, num_succ n)
    apply @pt_IH ?_ n (Classical.choice $ SN_inv_appx $ .intro SN_n) rfl Red_z Red_f
    apply Prod.Lex.right'
    refine Nat.le_of_eq ?_ ; apply succ_len_v
    simp [num_succ]
