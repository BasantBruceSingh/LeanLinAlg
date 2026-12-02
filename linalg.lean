import Mathlib.Basic.Complex.Basic

open Complex

inductive ScalarField where
  | real
  | complex

abbrev ScalarField.scalar : ScalarField → Type
  | .real => ℝ
  | .complex => ℂ

abbrev Cn (field : ScalarField) := List field.scalar

noncomputable instance (field : ScalarField) : Add field.scalar := by
  cases field <;> infer_instance

noncomputable instance (field : ScalarField) : Neg field.scalar := by
  cases field <;> infer_instance

instance (field : ScalarField) : Zero field.scalar := by
  cases field <;> infer_instance

instance (field : ScalarField) : One field.scalar := by
  cases field <;> infer_instance

noncomputable instance (field : ScalarField) : Mul field.scalar := by
  cases field <;> infer_instance

noncomputable def add {field : ScalarField} (l1 l2 : Cn field) : Cn field :=
  match l1, l2 with
  | _, [] => []
  | [], _ => []
  | hd1 :: tl1, hd2 :: tl2 => (hd1 + hd2) :: add tl1 tl2

noncomputable def isZero (n : ℂ) : Bool := by
  classical
  exact if n = 0 then true else false

def zero_n {field : ScalarField} (n : Nat) : Cn field :=
  if n = 0 then [] else (0 : field.scalar) :: zero_n (n-1)

def map {field : ScalarField} (f : field.scalar → field.scalar) (v : Cn field) : Cn field :=
  match v with
  | [] => []
  | hd :: tl => f hd :: map f tl

noncomputable def neg {field : ScalarField} (v : Cn field) : Cn field :=
  map (fun x => -x) v

structure VectorSpace (field : ScalarField) (V : Type*) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : field.scalar → V → V

  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  neg_add : ∀ v, add (neg v) v = zero

  one_smul : ∀ v, smul 1 v = v
  mul_smul : ∀ a b v, smul (a * b) v = smul a (smul b v)
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b v, smul (a + b) v = add (smul a v) (smul b v)
