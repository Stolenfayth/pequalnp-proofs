import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_97387__k12

abbrev Forest := Nat → Nat × Nat

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Word} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Word}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Word)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha



def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Word}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Word} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : RowState} {bound : Bound}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List Bound} {state : RowState}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : PointWire rows) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Word) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Word}
    {src dst : Word} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List Bound}
    {source destination : Bound} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Word) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Word} {witnesses : List Witness} {S : Finset Word} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Word} {witnesses : List Witness} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Word} {witnesses : List Witness} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Word) (chart : Option RowChart) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Word} {chart : Option RowChart}
    (ok : chartCheck goal chart = true) (c : RowChart) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : RowState}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : RowState := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array WordMoveStep) (indices : List Nat) : WordMove :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let y : Fin n → Bool := fun k => j.testBit k.val
    have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
      beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hfg : goal.getLsbD j = f y :=
      beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn y)).getD C.output false = f y at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega


def sBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def targetWord : Word := 0x30357000313570013035755575757

def p0a2bMask : Word := 0x50505050505050505050505050505050
abbrev p0a2bGoal : Word := targetWord &&& p0a2bMask
def p0a2bStock := projectDAGStock p0a2bMask sBase [1, 3, 4, 5, 6]
def p0a2bFact : Bound := (p0a2bMask,p0a2bStock,8,p0a2bGoal)
def p0a2bWitnesses := unpackWitnesses p0a2bStock [26678, 280620, 543798, 792620, 1055822]
def p0a2bCuts : List Bound := []
def p0a2bLinks : DagLinks := dagLookupLinks 0xa00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a009659038e18e08458217c37c07c07c07257207207016a36436216205855615415215014e14c14a14814803e503e001 0x7b870e24b17310233143e011058f2019e3f03c7c050f70e1bc962d620446287c021e01e3b63474638e4071c61c3792c58c4084c50f804360306a680d0ca198083293c63260c009178082ec385b258b1881018a1f00856c78a80d14998280404f278980712b1824028478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 7 0 6
def p0a2bData : Forest := fun i => decodeNode 5 17 0x18f3a679d03ce814730e340799634c18e600731871492ca01844d0206510010849e3e4c1e048f010761c324b18c40c63c581a28cc12080893c380e198c0a0504c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def p0a2bStates := dagTrace p0a2bMask p0a2bStock 7 p0a2bData
def p0a2bMoveCert : List (DagMoveRecord 256) := []
def p0a2bMoves := dagMoves p0a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bAutos : DagMovesOK p0a2bMask p0a2bGoal 256 p0a2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2bSample : DagSample := (0x2a070ec662a1105c262f0787c1e16070a81416030a834160d09c1e1b078580e2a11858262a0589c461e0d06c34361309c0e2e1306c26361909c4c3a0d06c16,28)
def p0a2bTags := dagTraceTags p0a2bMask 28 (dagTagBases p0a2bStock 0x60024ac506131a8f78b038e9c0e45c1fc51 0xe952cee56ad39bed4ab331eb56ec5c18555 28) 7 p0a2bData
def p0a2bCheck := dagCheckNode p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) 66 p0a2bStates p0a2bMoves p0a2bLinks p0a2bSample p0a2bTags
def p0a2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2bStock 7 token
  !dagAllowedRoot p0a2bWitnesses s.2.1 || dagLocal p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) s ||
  dagRef 66 p0a2bStates p0a2bMoves p0a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bRootAll_0 : treeBlock 0 32 p0a2bRootAt = true := by decide +kernel
theorem p0a2bRootAll : treeBlock 0 32 p0a2bRootAt = true := p0a2bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_0 : treeBlock 0 16 p0a2bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_16 : treeBlock 16 16 p0a2bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_32 : treeBlock 32 16 p0a2bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_48 : treeBlock 48 16 p0a2bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_64 : treeBlock 64 2 p0a2bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_m1_0 : treeBlock 0 32 p0a2bCheck = true := @treeBlock_merge 0 16 16 p0a2bCheck p0a2bNodeAll_0 p0a2bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_m1_32 : treeBlock 32 32 p0a2bCheck = true := @treeBlock_merge 32 16 16 p0a2bCheck p0a2bNodeAll_32 p0a2bNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_m2_0 : treeBlock 0 64 p0a2bCheck = true := @treeBlock_merge 0 32 32 p0a2bCheck p0a2bNodeAll_m1_0 p0a2bNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_m3_0 : treeBlock 0 66 p0a2bCheck = true := @treeBlock_merge 0 64 2 p0a2bCheck p0a2bNodeAll_m2_0 p0a2bNodeAll_64
theorem p0a2bNodeAll : treeBlock 0 66 p0a2bCheck = true := p0a2bNodeAll_m3_0
theorem p0a2bRoots : dagCheckRoots p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) p0a2bWitnesses (dagRef 66 p0a2bStates p0a2bMoves p0a2bLinks 0) p0a2bStock 7 = true := p0a2bRootAll
theorem p0a2bKnown : Known p0a2bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bLower : Lower p0a2bMask p0a2bStock p0a2bGoal 8 := by
  apply lowerDag _ _ _ _ p0a2bAutos _ _ _ p0a2bKnown _ p0a2bRoots p0a2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a5b6bMask : Word := 0x11111111000000000000000000000000
abbrev p0a1a5b6bGoal : Word := targetWord &&& p0a1a5b6bMask
def p0a1a5b6bStock := projectDAGStock p0a1a5b6bMask sBase [2, 3, 4]
def p0a1a5b6bFact : Bound := (p0a1a5b6bMask,p0a1a5b6bStock,5,p0a1a5b6bGoal)
def p0a1a5b6bWitnesses := unpackWitnesses p0a1a5b6bStock [53356, 313452, 575604]
def p0a1a5b6bCuts : List Bound := []
def p0a1a5b6bLinks : DagLinks := dagLookupLinks 0x10840e1 0x78813142020007 5 2 11 3 0 3
def p0a1a5b6bData : Forest := fun i => decodeNode 1 12 0xc4162901100e i
def p0a1a5b6bStates := dagTrace p0a1a5b6bMask p0a1a5b6bStock 4 p0a1a5b6bData
def p0a1a5b6bMoveCert : List (DagMoveRecord 256) := []
def p0a1a5b6bMoves := dagMoves p0a1a5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5b6bAutos : DagMovesOK p0a1a5b6bMask p0a1a5b6bGoal 256 p0a1a5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a5b6bSample : DagSample := (0x3c1c0e8703c1a0d8683a190d864,6)
def p0a1a5b6bTags := dagTraceTags p0a1a5b6bMask 6 (dagTagBases p0a1a5b6bStock 0x30303 0x3ab57 6) 4 p0a1a5b6bData
def p0a1a5b6bCheck := dagCheckNode p0a1a5b6bMask p0a1a5b6bGoal none (dagKnownCloses p0a1a5b6bGoal p0a1a5b6bCuts) 4 p0a1a5b6bStates p0a1a5b6bMoves p0a1a5b6bLinks p0a1a5b6bSample p0a1a5b6bTags
def p0a1a5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a5b6bStock 4 token
  !dagAllowedRoot p0a1a5b6bWitnesses s.2.1 || dagLocal p0a1a5b6bMask p0a1a5b6bGoal none (dagKnownCloses p0a1a5b6bGoal p0a1a5b6bCuts) s ||
  dagRef 4 p0a1a5b6bStates p0a1a5b6bMoves p0a1a5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5b6bRootAll_0 : treeBlock 0 8 p0a1a5b6bRootAt = true := by decide +kernel
theorem p0a1a5b6bRootAll : treeBlock 0 8 p0a1a5b6bRootAt = true := p0a1a5b6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5b6bNodeAll_0 : treeBlock 0 4 p0a1a5b6bCheck = true := by decide +kernel
theorem p0a1a5b6bNodeAll : treeBlock 0 4 p0a1a5b6bCheck = true := p0a1a5b6bNodeAll_0
theorem p0a1a5b6bRoots : dagCheckRoots p0a1a5b6bMask p0a1a5b6bGoal none (dagKnownCloses p0a1a5b6bGoal p0a1a5b6bCuts) p0a1a5b6bWitnesses (dagRef 4 p0a1a5b6bStates p0a1a5b6bMoves p0a1a5b6bLinks 0) p0a1a5b6bStock 4 = true := p0a1a5b6bRootAll
theorem p0a1a5b6bKnown : Known p0a1a5b6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5b6bLower : Lower p0a1a5b6bMask p0a1a5b6bStock p0a1a5b6bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a5b6bAutos _ _ _ p0a1a5b6bKnown _ p0a1a5b6bRoots p0a1a5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a5bMask : Word := 0x11111111000000001111111100000000
abbrev p0a1a5bGoal : Word := targetWord &&& p0a1a5bMask
def p0a1a5bStock := projectDAGStock p0a1a5bMask sBase [2, 3, 4, 6]
def p0a1a5bFact : Bound := (p0a1a5bMask,p0a1a5bStock,6,p0a1a5bGoal)
def p0a1a5bWitnesses := unpackWitnesses p0a1a5bStock [20524, 280620, 544824, 813172]
def p0a1a5bCuts : List Bound := [p0a1a5b6bFact]
def p0a1a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a5bData : Forest := fun _ => (0,0)
def p0a1a5bStates := dagTrace p0a1a5bMask p0a1a5bStock 5 p0a1a5bData
def p0a1a5bMoveCert : List (DagMoveRecord 256) := []
def p0a1a5bMoves := dagMoves p0a1a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5bAutos : DagMovesOK p0a1a5bMask p0a1a5bGoal 256 p0a1a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a5bSample : DagSample := (0,0)
def p0a1a5bTags : Nat → List DagSignals := fun _ => []
def p0a1a5bCheck := dagCheckNode p0a1a5bMask p0a1a5bGoal none (dagKnownCloses p0a1a5bGoal p0a1a5bCuts) 0 p0a1a5bStates p0a1a5bMoves p0a1a5bLinks p0a1a5bSample p0a1a5bTags
def p0a1a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a5bStock 5 token
  !dagAllowedRoot p0a1a5bWitnesses s.2.1 || dagLocal p0a1a5bMask p0a1a5bGoal none (dagKnownCloses p0a1a5bGoal p0a1a5bCuts) s ||
  dagRef 0 p0a1a5bStates p0a1a5bMoves p0a1a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5bRootAll_0 : treeBlock 0 16 p0a1a5bRootAt = true := by decide +kernel
theorem p0a1a5bRootAll : treeBlock 0 16 p0a1a5bRootAt = true := p0a1a5bRootAll_0
theorem p0a1a5bNodeAll : treeBlock 0 0 p0a1a5bCheck = true := rfl
theorem p0a1a5bRoots : dagCheckRoots p0a1a5bMask p0a1a5bGoal none (dagKnownCloses p0a1a5bGoal p0a1a5bCuts) p0a1a5bWitnesses (dagRef 0 p0a1a5bStates p0a1a5bMoves p0a1a5bLinks 0) p0a1a5bStock 5 = true := p0a1a5bRootAll
theorem p0a1a5bKnown : Known p0a1a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5bLower : Lower p0a1a5bMask p0a1a5bStock p0a1a5bGoal 6 := by
  apply lowerDag _ _ _ _ p0a1a5bAutos _ _ _ p0a1a5bKnown _ p0a1a5bRoots p0a1a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1aMask : Word := 0x11111111111111111111111111111111
abbrev p0a1aGoal : Word := targetWord &&& p0a1aMask
def p0a1aStock := projectDAGStock p0a1aMask sBase [2, 3, 4, 5, 6]
def p0a1aFact : Bound := (p0a1aMask,p0a1aStock,7,p0a1aGoal)
def p0a1aWitnesses := unpackWitnesses p0a1aStock [20524, 280620, 544824, 792620, 1058900]
def p0a1aCuts : List Bound := [p0a1a5bFact]
def p0a1aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1aData : Forest := fun _ => (0,0)
def p0a1aStates := dagTrace p0a1aMask p0a1aStock 6 p0a1aData
def p0a1aMoveCert : List (DagMoveRecord 256) := []
def p0a1aMoves := dagMoves p0a1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aAutos : DagMovesOK p0a1aMask p0a1aGoal 256 p0a1aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1aSample : DagSample := (0,0)
def p0a1aTags : Nat → List DagSignals := fun _ => []
def p0a1aCheck := dagCheckNode p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) 0 p0a1aStates p0a1aMoves p0a1aLinks p0a1aSample p0a1aTags
def p0a1aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1aStock 6 token
  !dagAllowedRoot p0a1aWitnesses s.2.1 || dagLocal p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) s ||
  dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aRootAll_0 : treeBlock 0 32 p0a1aRootAt = true := by decide +kernel
theorem p0a1aRootAll : treeBlock 0 32 p0a1aRootAt = true := p0a1aRootAll_0
theorem p0a1aNodeAll : treeBlock 0 0 p0a1aCheck = true := rfl
theorem p0a1aRoots : dagCheckRoots p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) p0a1aWitnesses (dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0) p0a1aStock 6 = true := p0a1aRootAll
theorem p0a1aKnown : Known p0a1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aLower : Lower p0a1aMask p0a1aStock p0a1aGoal 7 := by
  apply lowerDag _ _ _ _ p0a1aAutos _ _ _ p0a1aKnown _ p0a1aRoots p0a1aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5b6aMask : Word := 0x505050500000000
abbrev p0a2a5b6aGoal : Word := targetWord &&& p0a2a5b6aMask
def p0a2a5b6aStock := projectDAGStock p0a2a5b6aMask sBase [1, 3, 4]
def p0a2a5b6aFact : Bound := (p0a2a5b6aMask,p0a2a5b6aStock,5,p0a2a5b6aGoal)
def p0a2a5b6aWitnesses := unpackWitnesses p0a2a5b6aStock [20522, 279594, 541746]
def p0a2a5b6aCuts : List Bound := []
def p0a2a5b6aLinks : DagLinks := dagLookupLinks 0x10840e1 0x78813142020007 5 2 11 3 0 3
def p0a2a5b6aData : Forest := fun i => decodeNode 1 12 0xc4162901100e i
def p0a2a5b6aStates := dagTrace p0a2a5b6aMask p0a2a5b6aStock 4 p0a2a5b6aData
def p0a2a5b6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5b6aMoves := dagMoves p0a2a5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5b6aAutos : DagMovesOK p0a2a5b6aMask p0a2a5b6aGoal 256 p0a2a5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5b6aSample : DagSample := (0x1c0c064301c0a05428190885422,6)
def p0a2a5b6aTags := dagTraceTags p0a2a5b6aMask 6 (dagTagBases p0a2a5b6aStock 0x30303 0x3ab57 6) 4 p0a2a5b6aData
def p0a2a5b6aCheck := dagCheckNode p0a2a5b6aMask p0a2a5b6aGoal none (dagKnownCloses p0a2a5b6aGoal p0a2a5b6aCuts) 4 p0a2a5b6aStates p0a2a5b6aMoves p0a2a5b6aLinks p0a2a5b6aSample p0a2a5b6aTags
def p0a2a5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5b6aStock 4 token
  !dagAllowedRoot p0a2a5b6aWitnesses s.2.1 || dagLocal p0a2a5b6aMask p0a2a5b6aGoal none (dagKnownCloses p0a2a5b6aGoal p0a2a5b6aCuts) s ||
  dagRef 4 p0a2a5b6aStates p0a2a5b6aMoves p0a2a5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5b6aRootAll_0 : treeBlock 0 8 p0a2a5b6aRootAt = true := by decide +kernel
theorem p0a2a5b6aRootAll : treeBlock 0 8 p0a2a5b6aRootAt = true := p0a2a5b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5b6aNodeAll_0 : treeBlock 0 4 p0a2a5b6aCheck = true := by decide +kernel
theorem p0a2a5b6aNodeAll : treeBlock 0 4 p0a2a5b6aCheck = true := p0a2a5b6aNodeAll_0
theorem p0a2a5b6aRoots : dagCheckRoots p0a2a5b6aMask p0a2a5b6aGoal none (dagKnownCloses p0a2a5b6aGoal p0a2a5b6aCuts) p0a2a5b6aWitnesses (dagRef 4 p0a2a5b6aStates p0a2a5b6aMoves p0a2a5b6aLinks 0) p0a2a5b6aStock 4 = true := p0a2a5b6aRootAll
theorem p0a2a5b6aKnown : Known p0a2a5b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5b6aLower : Lower p0a2a5b6aMask p0a2a5b6aStock p0a2a5b6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a5b6aAutos _ _ _ p0a2a5b6aKnown _ p0a2a5b6aRoots p0a2a5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a5b6aMask : Word := 0x5555555500000000
abbrev p0a5b6aGoal : Word := targetWord &&& p0a5b6aMask
def p0a5b6aStock := projectDAGStock p0a5b6aMask sBase [1, 2, 3, 4]
def p0a5b6aFact : Bound := (p0a5b6aMask,p0a5b6aStock,6,p0a5b6aGoal)
def p0a5b6aWitnesses := unpackWitnesses p0a5b6aStock [20522, 282668, 541738, 803890]
def p0a5b6aCuts : List Bound := [p0a2a5b6aFact]
def p0a5b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5b6aData : Forest := fun _ => (0,0)
def p0a5b6aStates := dagTrace p0a5b6aMask p0a5b6aStock 5 p0a5b6aData
def p0a5b6aMoveCert : List (DagMoveRecord 256) := []
def p0a5b6aMoves := dagMoves p0a5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6aAutos : DagMovesOK p0a5b6aMask p0a5b6aGoal 256 p0a5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5b6aSample : DagSample := (0,0)
def p0a5b6aTags : Nat → List DagSignals := fun _ => []
def p0a5b6aCheck := dagCheckNode p0a5b6aMask p0a5b6aGoal none (dagKnownCloses p0a5b6aGoal p0a5b6aCuts) 0 p0a5b6aStates p0a5b6aMoves p0a5b6aLinks p0a5b6aSample p0a5b6aTags
def p0a5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5b6aStock 5 token
  !dagAllowedRoot p0a5b6aWitnesses s.2.1 || dagLocal p0a5b6aMask p0a5b6aGoal none (dagKnownCloses p0a5b6aGoal p0a5b6aCuts) s ||
  dagRef 0 p0a5b6aStates p0a5b6aMoves p0a5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6aRootAll_0 : treeBlock 0 16 p0a5b6aRootAt = true := by decide +kernel
theorem p0a5b6aRootAll : treeBlock 0 16 p0a5b6aRootAt = true := p0a5b6aRootAll_0
theorem p0a5b6aNodeAll : treeBlock 0 0 p0a5b6aCheck = true := rfl
theorem p0a5b6aRoots : dagCheckRoots p0a5b6aMask p0a5b6aGoal none (dagKnownCloses p0a5b6aGoal p0a5b6aCuts) p0a5b6aWitnesses (dagRef 0 p0a5b6aStates p0a5b6aMoves p0a5b6aLinks 0) p0a5b6aStock 5 = true := p0a5b6aRootAll
theorem p0a5b6aKnown : Known p0a5b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6aLower : Lower p0a5b6aMask p0a5b6aStock p0a5b6aGoal 6 := by
  apply lowerDag _ _ _ _ p0a5b6aAutos _ _ _ p0a5b6aKnown _ p0a5b6aRoots p0a5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5b6bMask : Word := 0x55555555000000000000000000000000
abbrev p0a5b6bGoal : Word := targetWord &&& p0a5b6bMask
def p0a5b6bStock := projectDAGStock p0a5b6bMask sBase [1, 2, 3, 4]
def p0a5b6bFact : Bound := (p0a5b6bMask,p0a5b6bStock,6,p0a5b6bGoal)
def p0a5b6bWitnesses := unpackWitnesses p0a5b6bStock [53354, 315500, 574570, 836722]
def p0a5b6bCuts : List Bound := [p0a1a5b6bFact]
def p0a5b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5b6bData : Forest := fun _ => (0,0)
def p0a5b6bStates := dagTrace p0a5b6bMask p0a5b6bStock 5 p0a5b6bData
def p0a5b6bMoveCert : List (DagMoveRecord 256) := []
def p0a5b6bMoves := dagMoves p0a5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6bAutos : DagMovesOK p0a5b6bMask p0a5b6bGoal 256 p0a5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a5b6bSample : DagSample := (0,0)
def p0a5b6bTags : Nat → List DagSignals := fun _ => []
def p0a5b6bCheck := dagCheckNode p0a5b6bMask p0a5b6bGoal none (dagKnownCloses p0a5b6bGoal p0a5b6bCuts) 0 p0a5b6bStates p0a5b6bMoves p0a5b6bLinks p0a5b6bSample p0a5b6bTags
def p0a5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a5b6bStock 5 token
  !dagAllowedRoot p0a5b6bWitnesses s.2.1 || dagLocal p0a5b6bMask p0a5b6bGoal none (dagKnownCloses p0a5b6bGoal p0a5b6bCuts) s ||
  dagRef 0 p0a5b6bStates p0a5b6bMoves p0a5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6bRootAll_0 : treeBlock 0 16 p0a5b6bRootAt = true := by decide +kernel
theorem p0a5b6bRootAll : treeBlock 0 16 p0a5b6bRootAt = true := p0a5b6bRootAll_0
theorem p0a5b6bNodeAll : treeBlock 0 0 p0a5b6bCheck = true := rfl
theorem p0a5b6bRoots : dagCheckRoots p0a5b6bMask p0a5b6bGoal none (dagKnownCloses p0a5b6bGoal p0a5b6bCuts) p0a5b6bWitnesses (dagRef 0 p0a5b6bStates p0a5b6bMoves p0a5b6bLinks 0) p0a5b6bStock 5 = true := p0a5b6bRootAll
theorem p0a5b6bKnown : Known p0a5b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5b6bLower : Lower p0a5b6bMask p0a5b6bStock p0a5b6bGoal 6 := by
  apply lowerDag _ _ _ _ p0a5b6bAutos _ _ _ p0a5b6bKnown _ p0a5b6bRoots p0a5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5bMask : Word := 0x5050505000000000505050500000000
abbrev p0a2a5bGoal : Word := targetWord &&& p0a2a5bMask
def p0a2a5bStock := projectDAGStock p0a2a5bMask sBase [1, 3, 4, 6]
def p0a2a5bFact : Bound := (p0a2a5bMask,p0a2a5bStock,5,p0a2a5bGoal)
def p0a2a5bWitnesses := unpackWitnesses p0a2a5bStock [20522, 279594, 541746]
def p0a2a5bCuts : List Bound := [p0a2a5b6aFact]
def p0a2a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a5bData : Forest := fun _ => (0,0)
def p0a2a5bStates := dagTrace p0a2a5bMask p0a2a5bStock 4 p0a2a5bData
def p0a2a5bMoveCert : List (DagMoveRecord 256) := []
def p0a2a5bMoves := dagMoves p0a2a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5bAutos : DagMovesOK p0a2a5bMask p0a2a5bGoal 256 p0a2a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5bSample : DagSample := (0,0)
def p0a2a5bTags : Nat → List DagSignals := fun _ => []
def p0a2a5bCheck := dagCheckNode p0a2a5bMask p0a2a5bGoal none (dagKnownCloses p0a2a5bGoal p0a2a5bCuts) 0 p0a2a5bStates p0a2a5bMoves p0a2a5bLinks p0a2a5bSample p0a2a5bTags
def p0a2a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5bStock 4 token
  !dagAllowedRoot p0a2a5bWitnesses s.2.1 || dagLocal p0a2a5bMask p0a2a5bGoal none (dagKnownCloses p0a2a5bGoal p0a2a5bCuts) s ||
  dagRef 0 p0a2a5bStates p0a2a5bMoves p0a2a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5bRootAll_0 : treeBlock 0 16 p0a2a5bRootAt = true := by decide +kernel
theorem p0a2a5bRootAll : treeBlock 0 16 p0a2a5bRootAt = true := p0a2a5bRootAll_0
theorem p0a2a5bNodeAll : treeBlock 0 0 p0a2a5bCheck = true := rfl
theorem p0a2a5bRoots : dagCheckRoots p0a2a5bMask p0a2a5bGoal none (dagKnownCloses p0a2a5bGoal p0a2a5bCuts) p0a2a5bWitnesses (dagRef 0 p0a2a5bStates p0a2a5bMoves p0a2a5bLinks 0) p0a2a5bStock 4 = true := p0a2a5bRootAll
theorem p0a2a5bKnown : Known p0a2a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5bLower : Lower p0a2a5bMask p0a2a5bStock p0a2a5bGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a5bAutos _ _ _ p0a2a5bKnown _ p0a2a5bRoots p0a2a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5bMask : Word := 0x55555555000000005555555500000000
abbrev p0a5bGoal : Word := targetWord &&& p0a5bMask
def p0a5bStock := projectDAGStock p0a5bMask sBase [1, 2, 3, 4, 6]
def p0a5bFact : Bound := (p0a5bMask,p0a5bStock,8,p0a5bGoal)
def p0a5bWitnesses := unpackWitnesses p0a5bStock [20522, 282668, 541738, 803890, 1075316]
def p0a5bCuts : List Bound := [p0a1a5bFact, p0a5b6aFact, p0a5b6bFact, p0a2a5b6aFact, p0a2a5bFact]
def p0a5bLinks : DagLinks := dagLookupLinks 0x162c58b14684280e4701 0x792c931c801c792c692d592c462b362726211620001f 7 3 12 4 0 4
def p0a5bData : Forest := fun i => decodeNode 3 15 0xc7200e492c525a64b0b1596272c42588080f8 i
def p0a5bStates := dagTrace p0a5bMask p0a5bStock 7 p0a5bData
def p0a5bMoveCert : List (DagMoveRecord 256) := []
def p0a5bMoves := dagMoves p0a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5bAutos : DagMovesOK p0a5bMask p0a5bGoal 256 p0a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0a5bSample : DagSample := (0x70701c0a05834351a0e8703c1a07834351886c261b0d0e834160a05428,13)
def p0a5bTags := dagTraceTags p0a5bMask 13 (dagTagBases p0a5bStock 0x13a0aa62a0c8b8030 0x3a4cee7b8cabc239 13) 7 p0a5bData
def p0a5bCheck := dagCheckNode p0a5bMask p0a5bGoal none (dagKnownCloses p0a5bGoal p0a5bCuts) 10 p0a5bStates p0a5bMoves p0a5bLinks p0a5bSample p0a5bTags
def p0a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0a5bStock 7 token
  !dagAllowedRoot p0a5bWitnesses s.2.1 || dagLocal p0a5bMask p0a5bGoal none (dagKnownCloses p0a5bGoal p0a5bCuts) s ||
  dagRef 10 p0a5bStates p0a5bMoves p0a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5bRootAll_0 : treeBlock 0 32 p0a5bRootAt = true := by decide +kernel
theorem p0a5bRootAll : treeBlock 0 32 p0a5bRootAt = true := p0a5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5bNodeAll_0 : treeBlock 0 10 p0a5bCheck = true := by decide +kernel
theorem p0a5bNodeAll : treeBlock 0 10 p0a5bCheck = true := p0a5bNodeAll_0
theorem p0a5bRoots : dagCheckRoots p0a5bMask p0a5bGoal none (dagKnownCloses p0a5bGoal p0a5bCuts) p0a5bWitnesses (dagRef 10 p0a5bStates p0a5bMoves p0a5bLinks 0) p0a5bStock 7 = true := p0a5bRootAll
theorem p0a5bKnown : Known p0a5bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5bLower) p0a2a5b6aLower) p0a5b6bLower) p0a5b6aLower) p0a1a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5bLower : Lower p0a5bMask p0a5bStock p0a5bGoal 8 := by
  apply lowerDag _ _ _ _ p0a5bAutos _ _ _ p0a5bKnown _ p0a5bRoots p0a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a6bMask : Word := 0x11111111111111110000000000000000
abbrev p0a1a6bGoal : Word := targetWord &&& p0a1a6bMask
def p0a1a6bStock := projectDAGStock p0a1a6bMask sBase [2, 3, 4, 5]
def p0a1a6bFact : Bound := (p0a1a6bMask,p0a1a6bStock,6,p0a1a6bGoal)
def p0a1a6bWitnesses := unpackWitnesses p0a1a6bStock [41044, 303192, 559188, 825452]
def p0a1a6bCuts : List Bound := [p0a1a5b6bFact]
def p0a1a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a6bData : Forest := fun _ => (0,0)
def p0a1a6bStates := dagTrace p0a1a6bMask p0a1a6bStock 5 p0a1a6bData
def p0a1a6bMoveCert : List (DagMoveRecord 256) := []
def p0a1a6bMoves := dagMoves p0a1a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6bAutos : DagMovesOK p0a1a6bMask p0a1a6bGoal 256 p0a1a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a6bSample : DagSample := (0,0)
def p0a1a6bTags : Nat → List DagSignals := fun _ => []
def p0a1a6bCheck := dagCheckNode p0a1a6bMask p0a1a6bGoal none (dagKnownCloses p0a1a6bGoal p0a1a6bCuts) 0 p0a1a6bStates p0a1a6bMoves p0a1a6bLinks p0a1a6bSample p0a1a6bTags
def p0a1a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a6bStock 5 token
  !dagAllowedRoot p0a1a6bWitnesses s.2.1 || dagLocal p0a1a6bMask p0a1a6bGoal none (dagKnownCloses p0a1a6bGoal p0a1a6bCuts) s ||
  dagRef 0 p0a1a6bStates p0a1a6bMoves p0a1a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6bRootAll_0 : treeBlock 0 16 p0a1a6bRootAt = true := by decide +kernel
theorem p0a1a6bRootAll : treeBlock 0 16 p0a1a6bRootAt = true := p0a1a6bRootAll_0
theorem p0a1a6bNodeAll : treeBlock 0 0 p0a1a6bCheck = true := rfl
theorem p0a1a6bRoots : dagCheckRoots p0a1a6bMask p0a1a6bGoal none (dagKnownCloses p0a1a6bGoal p0a1a6bCuts) p0a1a6bWitnesses (dagRef 0 p0a1a6bStates p0a1a6bMoves p0a1a6bLinks 0) p0a1a6bStock 5 = true := p0a1a6bRootAll
theorem p0a1a6bKnown : Known p0a1a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6bLower : Lower p0a1a6bMask p0a1a6bStock p0a1a6bGoal 6 := by
  apply lowerDag _ _ _ _ p0a1a6bAutos _ _ _ p0a1a6bKnown _ p0a1a6bRoots p0a1a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5a6bMask : Word := 0x50505050000000000000000
abbrev p0a2a5a6bGoal : Word := targetWord &&& p0a2a5a6bMask
def p0a2a5a6bStock := projectDAGStock p0a2a5a6bMask sBase [1, 3, 4]
def p0a2a5a6bFact : Bound := (p0a2a5a6bMask,p0a2a5a6bStock,5,p0a2a5a6bGoal)
def p0a2a5a6bWitnesses := unpackWitnesses p0a2a5a6bStock [36938, 296010, 558162]
def p0a2a5a6bCuts : List Bound := []
def p0a2a5a6bLinks : DagLinks := dagLookupLinks 0x10840e1 0x78813142020007 5 2 11 3 0 3
def p0a2a5a6bData : Forest := fun i => decodeNode 1 12 0xc4162901100e i
def p0a2a5a6bStates := dagTrace p0a2a5a6bMask p0a2a5a6bStock 4 p0a2a5a6bData
def p0a2a5a6bMoveCert : List (DagMoveRecord 256) := []
def p0a2a5a6bMoves := dagMoves p0a2a5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6bAutos : DagMovesOK p0a2a5a6bMask p0a2a5a6bGoal 256 p0a2a5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5a6bSample : DagSample := (0x2c140a4502c1209448291089442,6)
def p0a2a5a6bTags := dagTraceTags p0a2a5a6bMask 6 (dagTagBases p0a2a5a6bStock 0x30303 0x3ab57 6) 4 p0a2a5a6bData
def p0a2a5a6bCheck := dagCheckNode p0a2a5a6bMask p0a2a5a6bGoal none (dagKnownCloses p0a2a5a6bGoal p0a2a5a6bCuts) 4 p0a2a5a6bStates p0a2a5a6bMoves p0a2a5a6bLinks p0a2a5a6bSample p0a2a5a6bTags
def p0a2a5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5a6bStock 4 token
  !dagAllowedRoot p0a2a5a6bWitnesses s.2.1 || dagLocal p0a2a5a6bMask p0a2a5a6bGoal none (dagKnownCloses p0a2a5a6bGoal p0a2a5a6bCuts) s ||
  dagRef 4 p0a2a5a6bStates p0a2a5a6bMoves p0a2a5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6bRootAll_0 : treeBlock 0 8 p0a2a5a6bRootAt = true := by decide +kernel
theorem p0a2a5a6bRootAll : treeBlock 0 8 p0a2a5a6bRootAt = true := p0a2a5a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6bNodeAll_0 : treeBlock 0 4 p0a2a5a6bCheck = true := by decide +kernel
theorem p0a2a5a6bNodeAll : treeBlock 0 4 p0a2a5a6bCheck = true := p0a2a5a6bNodeAll_0
theorem p0a2a5a6bRoots : dagCheckRoots p0a2a5a6bMask p0a2a5a6bGoal none (dagKnownCloses p0a2a5a6bGoal p0a2a5a6bCuts) p0a2a5a6bWitnesses (dagRef 4 p0a2a5a6bStates p0a2a5a6bMoves p0a2a5a6bLinks 0) p0a2a5a6bStock 4 = true := p0a2a5a6bRootAll
theorem p0a2a5a6bKnown : Known p0a2a5a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6bLower : Lower p0a2a5a6bMask p0a2a5a6bStock p0a2a5a6bGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a5a6bAutos _ _ _ p0a2a5a6bKnown _ p0a2a5a6bRoots p0a2a5a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a5a6bMask : Word := 0x555555550000000000000000
abbrev p0a5a6bGoal : Word := targetWord &&& p0a5a6bMask
def p0a5a6bStock := projectDAGStock p0a5a6bMask sBase [1, 2, 3, 4]
def p0a5a6bFact : Bound := (p0a5a6bMask,p0a5a6bStock,6,p0a5a6bGoal)
def p0a5a6bWitnesses := unpackWitnesses p0a5a6bStock [36938, 303188, 558154, 820306]
def p0a5a6bCuts : List Bound := [p0a2a5a6bFact]
def p0a5a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5a6bData : Forest := fun _ => (0,0)
def p0a5a6bStates := dagTrace p0a5a6bMask p0a5a6bStock 5 p0a5a6bData
def p0a5a6bMoveCert : List (DagMoveRecord 256) := []
def p0a5a6bMoves := dagMoves p0a5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6bAutos : DagMovesOK p0a5a6bMask p0a5a6bGoal 256 p0a5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a5a6bSample : DagSample := (0,0)
def p0a5a6bTags : Nat → List DagSignals := fun _ => []
def p0a5a6bCheck := dagCheckNode p0a5a6bMask p0a5a6bGoal none (dagKnownCloses p0a5a6bGoal p0a5a6bCuts) 0 p0a5a6bStates p0a5a6bMoves p0a5a6bLinks p0a5a6bSample p0a5a6bTags
def p0a5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a5a6bStock 5 token
  !dagAllowedRoot p0a5a6bWitnesses s.2.1 || dagLocal p0a5a6bMask p0a5a6bGoal none (dagKnownCloses p0a5a6bGoal p0a5a6bCuts) s ||
  dagRef 0 p0a5a6bStates p0a5a6bMoves p0a5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6bRootAll_0 : treeBlock 0 16 p0a5a6bRootAt = true := by decide +kernel
theorem p0a5a6bRootAll : treeBlock 0 16 p0a5a6bRootAt = true := p0a5a6bRootAll_0
theorem p0a5a6bNodeAll : treeBlock 0 0 p0a5a6bCheck = true := rfl
theorem p0a5a6bRoots : dagCheckRoots p0a5a6bMask p0a5a6bGoal none (dagKnownCloses p0a5a6bGoal p0a5a6bCuts) p0a5a6bWitnesses (dagRef 0 p0a5a6bStates p0a5a6bMoves p0a5a6bLinks 0) p0a5a6bStock 5 = true := p0a5a6bRootAll
theorem p0a5a6bKnown : Known p0a5a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6bLower : Lower p0a5a6bMask p0a5a6bStock p0a5a6bGoal 6 := by
  apply lowerDag _ _ _ _ p0a5a6bAutos _ _ _ p0a5a6bKnown _ p0a5a6bRoots p0a5a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a6bMask : Word := 0x5050505050505050000000000000000
abbrev p0a2a6bGoal : Word := targetWord &&& p0a2a6bMask
def p0a2a6bStock := projectDAGStock p0a2a6bMask sBase [1, 3, 4, 5]
def p0a2a6bFact : Bound := (p0a2a6bMask,p0a2a6bStock,5,p0a2a6bGoal)
def p0a2a6bWitnesses := unpackWitnesses p0a2a6bStock [36938, 296010, 558162]
def p0a2a6bCuts : List Bound := [p0a2a5a6bFact]
def p0a2a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a6bData : Forest := fun _ => (0,0)
def p0a2a6bStates := dagTrace p0a2a6bMask p0a2a6bStock 4 p0a2a6bData
def p0a2a6bMoveCert : List (DagMoveRecord 256) := []
def p0a2a6bMoves := dagMoves p0a2a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bAutos : DagMovesOK p0a2a6bMask p0a2a6bGoal 256 p0a2a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6bSample : DagSample := (0,0)
def p0a2a6bTags : Nat → List DagSignals := fun _ => []
def p0a2a6bCheck := dagCheckNode p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) 0 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks p0a2a6bSample p0a2a6bTags
def p0a2a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6bStock 4 token
  !dagAllowedRoot p0a2a6bWitnesses s.2.1 || dagLocal p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) s ||
  dagRef 0 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bRootAll_0 : treeBlock 0 16 p0a2a6bRootAt = true := by decide +kernel
theorem p0a2a6bRootAll : treeBlock 0 16 p0a2a6bRootAt = true := p0a2a6bRootAll_0
theorem p0a2a6bNodeAll : treeBlock 0 0 p0a2a6bCheck = true := rfl
theorem p0a2a6bRoots : dagCheckRoots p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) p0a2a6bWitnesses (dagRef 0 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks 0) p0a2a6bStock 4 = true := p0a2a6bRootAll
theorem p0a2a6bKnown : Known p0a2a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bLower : Lower p0a2a6bMask p0a2a6bStock p0a2a6bGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a6bAutos _ _ _ p0a2a6bKnown _ p0a2a6bRoots p0a2a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a6bMask : Word := 0x55555555555555550000000000000000
abbrev p0a6bGoal : Word := targetWord &&& p0a6bMask
def p0a6bStock := projectDAGStock p0a6bMask sBase [1, 2, 3, 4, 5]
def p0a6bFact : Bound := (p0a6bMask,p0a6bStock,8,p0a6bGoal)
def p0a6bWitnesses := unpackWitnesses p0a6bStock [36938, 303188, 558154, 820306, 1087596]
def p0a6bCuts : List Bound := [p0a1a6bFact, p0a5a6bFact, p0a5b6bFact, p0a2a5a6bFact, p0a2a6bFact]
def p0a6bLinks : DagLinks := dagLookupLinks 0x162c58b14684280e4701 0x792c931c801c792c692d592c462b362726211620001f 7 3 12 4 0 4
def p0a6bData : Forest := fun i => decodeNode 3 15 0xc7200e492c525a64b0b1596272c42588080f8 i
def p0a6bStates := dagTrace p0a6bMask p0a6bStock 7 p0a6bData
def p0a6bMoveCert : List (DagMoveRecord 256) := []
def p0a6bMoves := dagMoves p0a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bAutos : DagMovesOK p0a6bMask p0a6bGoal 256 p0a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a6bSample : DagSample := (0xb0682c140a84c27130d8683c1c0b84c391889c46391c0a850361309448,13)
def p0a6bTags := dagTraceTags p0a6bMask 13 (dagTagBases p0a6bStock 0x11a84465d0cca4030 0x1aae766f4ceac239 13) 7 p0a6bData
def p0a6bCheck := dagCheckNode p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) 10 p0a6bStates p0a6bMoves p0a6bLinks p0a6bSample p0a6bTags
def p0a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a6bStock 7 token
  !dagAllowedRoot p0a6bWitnesses s.2.1 || dagLocal p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) s ||
  dagRef 10 p0a6bStates p0a6bMoves p0a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bRootAll_0 : treeBlock 0 32 p0a6bRootAt = true := by decide +kernel
theorem p0a6bRootAll : treeBlock 0 32 p0a6bRootAt = true := p0a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bNodeAll_0 : treeBlock 0 10 p0a6bCheck = true := by decide +kernel
theorem p0a6bNodeAll : treeBlock 0 10 p0a6bCheck = true := p0a6bNodeAll_0
theorem p0a6bRoots : dagCheckRoots p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) p0a6bWitnesses (dagRef 10 p0a6bStates p0a6bMoves p0a6bLinks 0) p0a6bStock 7 = true := p0a6bRootAll
theorem p0a6bKnown : Known p0a6bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6bLower) p0a2a5a6bLower) p0a5b6bLower) p0a5a6bLower) p0a1a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bLower : Lower p0a6bMask p0a6bStock p0a6bGoal 8 := by
  apply lowerDag _ _ _ _ p0a6bAutos _ _ _ p0a6bKnown _ p0a6bRoots p0a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a5aMask : Word := 0x50505050000000005050505
abbrev p0a2a5aGoal : Word := targetWord &&& p0a2a5aMask
def p0a2a5aStock := projectDAGStock p0a2a5aMask sBase [1, 3, 4, 6]
def p0a2a5aFact : Bound := (p0a2a5aMask,p0a2a5aStock,6,p0a2a5aGoal)
def p0a2a5aWitnesses := unpackWitnesses p0a2a5aStock [36938, 296010, 558162, 791626]
def p0a2a5aCuts : List Bound := [p0a2a5a6bFact]
def p0a2a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a5aData : Forest := fun _ => (0,0)
def p0a2a5aStates := dagTrace p0a2a5aMask p0a2a5aStock 5 p0a2a5aData
def p0a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5aMoves := dagMoves p0a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aAutos : DagMovesOK p0a2a5aMask p0a2a5aGoal 256 p0a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5aSample : DagSample := (0,0)
def p0a2a5aTags : Nat → List DagSignals := fun _ => []
def p0a2a5aCheck := dagCheckNode p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks p0a2a5aSample p0a2a5aTags
def p0a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5aStock 5 token
  !dagAllowedRoot p0a2a5aWitnesses s.2.1 || dagLocal p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) s ||
  dagRef 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aRootAll_0 : treeBlock 0 16 p0a2a5aRootAt = true := by decide +kernel
theorem p0a2a5aRootAll : treeBlock 0 16 p0a2a5aRootAt = true := p0a2a5aRootAll_0
theorem p0a2a5aNodeAll : treeBlock 0 0 p0a2a5aCheck = true := rfl
theorem p0a2a5aRoots : dagCheckRoots p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) p0a2a5aWitnesses (dagRef 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0) p0a2a5aStock 5 = true := p0a2a5aRootAll
theorem p0a2a5aKnown : Known p0a2a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aLower : Lower p0a2a5aMask p0a2a5aStock p0a2a5aGoal 6 := by
  apply lowerDag _ _ _ _ p0a2a5aAutos _ _ _ p0a2a5aKnown _ p0a2a5aRoots p0a2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2aMask : Word := 0x5050505050505050505050505050505
abbrev p0a2aGoal : Word := targetWord &&& p0a2aMask
def p0a2aStock := projectDAGStock p0a2aMask sBase [1, 3, 4, 5, 6]
def p0a2aFact : Bound := (p0a2aMask,p0a2aStock,7,p0a2aGoal)
def p0a2aWitnesses := unpackWitnesses p0a2aStock [20522, 279594, 541746, 791594, 1053770]
def p0a2aCuts : List Bound := [p0a2a5aFact]
def p0a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2aData : Forest := fun _ => (0,0)
def p0a2aStates := dagTrace p0a2aMask p0a2aStock 6 p0a2aData
def p0a2aMoveCert : List (DagMoveRecord 256) := []
def p0a2aMoves := dagMoves p0a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aAutos : DagMovesOK p0a2aMask p0a2aGoal 256 p0a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2aSample : DagSample := (0,0)
def p0a2aTags : Nat → List DagSignals := fun _ => []
def p0a2aCheck := dagCheckNode p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) 0 p0a2aStates p0a2aMoves p0a2aLinks p0a2aSample p0a2aTags
def p0a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2aStock 6 token
  !dagAllowedRoot p0a2aWitnesses s.2.1 || dagLocal p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) s ||
  dagRef 0 p0a2aStates p0a2aMoves p0a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aRootAll_0 : treeBlock 0 32 p0a2aRootAt = true := by decide +kernel
theorem p0a2aRootAll : treeBlock 0 32 p0a2aRootAt = true := p0a2aRootAll_0
theorem p0a2aNodeAll : treeBlock 0 0 p0a2aCheck = true := rfl
theorem p0a2aRoots : dagCheckRoots p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) p0a2aWitnesses (dagRef 0 p0a2aStates p0a2aMoves p0a2aLinks 0) p0a2aStock 6 = true := p0a2aRootAll
theorem p0a2aKnown : Known p0a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aLower : Lower p0a2aMask p0a2aStock p0a2aGoal 7 := by
  apply lowerDag _ _ _ _ p0a2aAutos _ _ _ p0a2aKnown _ p0a2aRoots p0a2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5aMask : Word := 0x555555550000000055555555
abbrev p0a5aGoal : Word := targetWord &&& p0a5aMask
def p0a5aStock := projectDAGStock p0a5aMask sBase [1, 2, 3, 4, 6]
def p0a5aFact : Bound := (p0a5aMask,p0a5aStock,7,p0a5aGoal)
def p0a5aWitnesses := unpackWitnesses p0a5aStock [36938, 303188, 558154, 820306, 1053770]
def p0a5aCuts : List Bound := [p0a2a5aFact]
def p0a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5aData : Forest := fun _ => (0,0)
def p0a5aStates := dagTrace p0a5aMask p0a5aStock 6 p0a5aData
def p0a5aMoveCert : List (DagMoveRecord 256) := []
def p0a5aMoves := dagMoves p0a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aAutos : DagMovesOK p0a5aMask p0a5aGoal 256 p0a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5aSample : DagSample := (0,0)
def p0a5aTags : Nat → List DagSignals := fun _ => []
def p0a5aCheck := dagCheckNode p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) 0 p0a5aStates p0a5aMoves p0a5aLinks p0a5aSample p0a5aTags
def p0a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5aStock 6 token
  !dagAllowedRoot p0a5aWitnesses s.2.1 || dagLocal p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) s ||
  dagRef 0 p0a5aStates p0a5aMoves p0a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aRootAll_0 : treeBlock 0 32 p0a5aRootAt = true := by decide +kernel
theorem p0a5aRootAll : treeBlock 0 32 p0a5aRootAt = true := p0a5aRootAll_0
theorem p0a5aNodeAll : treeBlock 0 0 p0a5aCheck = true := rfl
theorem p0a5aRoots : dagCheckRoots p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) p0a5aWitnesses (dagRef 0 p0a5aStates p0a5aMoves p0a5aLinks 0) p0a5aStock 6 = true := p0a5aRootAll
theorem p0a5aKnown : Known p0a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aLower : Lower p0a5aMask p0a5aStock p0a5aGoal 7 := by
  apply lowerDag _ _ _ _ p0a5aAutos _ _ _ p0a5aKnown _ p0a5aRoots p0a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a3bMask : Word := 0x11001100110011001100110011001100
abbrev p0a1a3bGoal : Word := targetWord &&& p0a1a3bMask
def p0a1a3bStock := projectDAGStock p0a1a3bMask sBase [2, 4, 5, 6]
def p0a1a3bFact : Bound := (p0a1a3bMask,p0a1a3bStock,5,p0a1a3bGoal)
def p0a1a3bWitnesses := unpackWitnesses p0a1a3bStock [20524, 282680, 530476, 798808]
def p0a1a3bCuts : List Bound := []
def p0a1a3bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a3bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a3bStates := dagTrace p0a1a3bMask p0a1a3bStock 4 p0a1a3bData
def p0a1a3bMoveCert : List (DagMoveRecord 256) := []
def p0a1a3bMoves := dagMoves p0a1a3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3bAutos : DagMovesOK p0a1a3bMask p0a1a3bGoal 256 p0a1a3bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3bSample : DagSample := (0xb04c16130b01c1c060b0181c0a0580c,7)
def p0a1a3bTags := dagTraceTags p0a1a3bMask 7 (dagTagBases p0a1a3bStock 0xc008e71 0xa8aef21 7) 4 p0a1a3bData
def p0a1a3bCheck := dagCheckNode p0a1a3bMask p0a1a3bGoal none (dagKnownCloses p0a1a3bGoal p0a1a3bCuts) 1 p0a1a3bStates p0a1a3bMoves p0a1a3bLinks p0a1a3bSample p0a1a3bTags
def p0a1a3bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3bStock 4 token
  !dagAllowedRoot p0a1a3bWitnesses s.2.1 || dagLocal p0a1a3bMask p0a1a3bGoal none (dagKnownCloses p0a1a3bGoal p0a1a3bCuts) s ||
  dagRef 1 p0a1a3bStates p0a1a3bMoves p0a1a3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3bRootAll_0 : treeBlock 0 16 p0a1a3bRootAt = true := by decide +kernel
theorem p0a1a3bRootAll : treeBlock 0 16 p0a1a3bRootAt = true := p0a1a3bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3bNodeAll_0 : treeBlock 0 1 p0a1a3bCheck = true := by decide +kernel
theorem p0a1a3bNodeAll : treeBlock 0 1 p0a1a3bCheck = true := p0a1a3bNodeAll_0
theorem p0a1a3bRoots : dagCheckRoots p0a1a3bMask p0a1a3bGoal none (dagKnownCloses p0a1a3bGoal p0a1a3bCuts) p0a1a3bWitnesses (dagRef 1 p0a1a3bStates p0a1a3bMoves p0a1a3bLinks 0) p0a1a3bStock 4 = true := p0a1a3bRootAll
theorem p0a1a3bKnown : Known p0a1a3bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3bLower : Lower p0a1a3bMask p0a1a3bStock p0a1a3bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a3bAutos _ _ _ p0a1a3bKnown _ p0a1a3bRoots p0a1a3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a3bMask : Word := 0x55005500550055005500550055005500
abbrev p0a3bGoal : Word := targetWord &&& p0a3bMask
def p0a3bStock := projectDAGStock p0a3bMask sBase [1, 2, 4, 5, 6]
def p0a3bFact : Bound := (p0a3bMask,p0a3bStock,6,p0a3bGoal)
def p0a3bWitnesses := unpackWitnesses p0a3bStock [20522, 282668, 544824, 791594, 1053770]
def p0a3bCuts : List Bound := [p0a1a3bFact]
def p0a3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3bData : Forest := fun _ => (0,0)
def p0a3bStates := dagTrace p0a3bMask p0a3bStock 5 p0a3bData
def p0a3bMoveCert : List (DagMoveRecord 256) := []
def p0a3bMoves := dagMoves p0a3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bAutos : DagMovesOK p0a3bMask p0a3bGoal 256 p0a3bMoves := dagMovesOfCheck (by decide +kernel)
def p0a3bSample : DagSample := (0,0)
def p0a3bTags : Nat → List DagSignals := fun _ => []
def p0a3bCheck := dagCheckNode p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) 0 p0a3bStates p0a3bMoves p0a3bLinks p0a3bSample p0a3bTags
def p0a3bRootAt (token : Nat) : Bool :=
  let s := rootState p0a3bStock 5 token
  !dagAllowedRoot p0a3bWitnesses s.2.1 || dagLocal p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) s ||
  dagRef 0 p0a3bStates p0a3bMoves p0a3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bRootAll_0 : treeBlock 0 32 p0a3bRootAt = true := by decide +kernel
theorem p0a3bRootAll : treeBlock 0 32 p0a3bRootAt = true := p0a3bRootAll_0
theorem p0a3bNodeAll : treeBlock 0 0 p0a3bCheck = true := rfl
theorem p0a3bRoots : dagCheckRoots p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) p0a3bWitnesses (dagRef 0 p0a3bStates p0a3bMoves p0a3bLinks 0) p0a3bStock 5 = true := p0a3bRootAll
theorem p0a3bKnown : Known p0a3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bLower : Lower p0a3bMask p0a3bStock p0a3bGoal 6 := by
  apply lowerDag _ _ _ _ p0a3bAutos _ _ _ p0a3bKnown _ p0a3bRoots p0a3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a6aMask : Word := 0x505050505050505
abbrev p0a2a6aGoal : Word := targetWord &&& p0a2a6aMask
def p0a2a6aStock := projectDAGStock p0a2a6aMask sBase [1, 3, 4, 5]
def p0a2a6aFact : Bound := (p0a2a6aMask,p0a2a6aStock,6,p0a2a6aGoal)
def p0a2a6aWitnesses := unpackWitnesses p0a2a6aStock [20522, 279594, 541746, 791594]
def p0a2a6aCuts : List Bound := [p0a2a5b6aFact]
def p0a2a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a6aData : Forest := fun _ => (0,0)
def p0a2a6aStates := dagTrace p0a2a6aMask p0a2a6aStock 5 p0a2a6aData
def p0a2a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a6aMoves := dagMoves p0a2a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aAutos : DagMovesOK p0a2a6aMask p0a2a6aGoal 256 p0a2a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6aSample : DagSample := (0,0)
def p0a2a6aTags : Nat → List DagSignals := fun _ => []
def p0a2a6aCheck := dagCheckNode p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) 0 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks p0a2a6aSample p0a2a6aTags
def p0a2a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6aStock 5 token
  !dagAllowedRoot p0a2a6aWitnesses s.2.1 || dagLocal p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) s ||
  dagRef 0 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aRootAll_0 : treeBlock 0 16 p0a2a6aRootAt = true := by decide +kernel
theorem p0a2a6aRootAll : treeBlock 0 16 p0a2a6aRootAt = true := p0a2a6aRootAll_0
theorem p0a2a6aNodeAll : treeBlock 0 0 p0a2a6aCheck = true := rfl
theorem p0a2a6aRoots : dagCheckRoots p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) p0a2a6aWitnesses (dagRef 0 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0) p0a2a6aStock 5 = true := p0a2a6aRootAll
theorem p0a2a6aKnown : Known p0a2a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aLower : Lower p0a2a6aMask p0a2a6aStock p0a2a6aGoal 6 := by
  apply lowerDag _ _ _ _ p0a2a6aAutos _ _ _ p0a2a6aKnown _ p0a2a6aRoots p0a2a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a6aMask : Word := 0x5555555555555555
abbrev p0a6aGoal : Word := targetWord &&& p0a6aMask
def p0a6aStock := projectDAGStock p0a6aMask sBase [1, 2, 3, 4, 5]
def p0a6aFact : Bound := (p0a6aMask,p0a6aStock,7,p0a6aGoal)
def p0a6aWitnesses := unpackWitnesses p0a6aStock [20522, 282668, 541738, 803890, 1053738]
def p0a6aCuts : List Bound := [p0a2a6aFact]
def p0a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a6aData : Forest := fun _ => (0,0)
def p0a6aStates := dagTrace p0a6aMask p0a6aStock 6 p0a6aData
def p0a6aMoveCert : List (DagMoveRecord 256) := []
def p0a6aMoves := dagMoves p0a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aAutos : DagMovesOK p0a6aMask p0a6aGoal 256 p0a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a6aSample : DagSample := (0,0)
def p0a6aTags : Nat → List DagSignals := fun _ => []
def p0a6aCheck := dagCheckNode p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) 0 p0a6aStates p0a6aMoves p0a6aLinks p0a6aSample p0a6aTags
def p0a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a6aStock 6 token
  !dagAllowedRoot p0a6aWitnesses s.2.1 || dagLocal p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) s ||
  dagRef 0 p0a6aStates p0a6aMoves p0a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aRootAll_0 : treeBlock 0 32 p0a6aRootAt = true := by decide +kernel
theorem p0a6aRootAll : treeBlock 0 32 p0a6aRootAt = true := p0a6aRootAll_0
theorem p0a6aNodeAll : treeBlock 0 0 p0a6aCheck = true := rfl
theorem p0a6aRoots : dagCheckRoots p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) p0a6aWitnesses (dagRef 0 p0a6aStates p0a6aMoves p0a6aLinks 0) p0a6aStock 6 = true := p0a6aRootAll
theorem p0a6aKnown : Known p0a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aLower : Lower p0a6aMask p0a6aStock p0a6aGoal 7 := by
  apply lowerDag _ _ _ _ p0a6aAutos _ _ _ p0a6aKnown _ p0a6aRoots p0a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3a4bMask : Word := 0x550000005500000055000000550000
abbrev p0a3a4bGoal : Word := targetWord &&& p0a3a4bMask
def p0a3a4bStock := projectDAGStock p0a3a4bMask sBase [1, 2, 5, 6]
def p0a3a4bFact : Bound := (p0a3a4bMask,p0a3a4bStock,5,p0a3a4bGoal)
def p0a3a4bWitnesses := unpackWitnesses p0a3a4bStock [24626, 303188, 533554, 795730]
def p0a3a4bCuts : List Bound := []
def p0a3a4bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a3a4bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a3a4bStates := dagTrace p0a3a4bMask p0a3a4bStock 4 p0a3a4bData
def p0a3a4bMoveCert : List (DagMoveRecord 256) := []
def p0a3a4bMoves := dagMoves p0a3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4bAutos : DagMovesOK p0a3a4bMask p0a3a4bGoal 256 p0a3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4bSample : DagSample := (0x190d0641629048a4503a0d06412,6)
def p0a3a4bTags := dagTraceTags p0a3a4bMask 6 (dagTagBases p0a3a4bStock 0x122c99 0x3b30bd 6) 4 p0a3a4bData
def p0a3a4bCheck := dagCheckNode p0a3a4bMask p0a3a4bGoal none (dagKnownCloses p0a3a4bGoal p0a3a4bCuts) 1 p0a3a4bStates p0a3a4bMoves p0a3a4bLinks p0a3a4bSample p0a3a4bTags
def p0a3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4bStock 4 token
  !dagAllowedRoot p0a3a4bWitnesses s.2.1 || dagLocal p0a3a4bMask p0a3a4bGoal none (dagKnownCloses p0a3a4bGoal p0a3a4bCuts) s ||
  dagRef 1 p0a3a4bStates p0a3a4bMoves p0a3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4bRootAll_0 : treeBlock 0 16 p0a3a4bRootAt = true := by decide +kernel
theorem p0a3a4bRootAll : treeBlock 0 16 p0a3a4bRootAt = true := p0a3a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4bNodeAll_0 : treeBlock 0 1 p0a3a4bCheck = true := by decide +kernel
theorem p0a3a4bNodeAll : treeBlock 0 1 p0a3a4bCheck = true := p0a3a4bNodeAll_0
theorem p0a3a4bRoots : dagCheckRoots p0a3a4bMask p0a3a4bGoal none (dagKnownCloses p0a3a4bGoal p0a3a4bCuts) p0a3a4bWitnesses (dagRef 1 p0a3a4bStates p0a3a4bMoves p0a3a4bLinks 0) p0a3a4bStock 4 = true := p0a3a4bRootAll
theorem p0a3a4bKnown : Known p0a3a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4bLower : Lower p0a3a4bMask p0a3a4bStock p0a3a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0a3a4bAutos _ _ _ p0a3a4bKnown _ p0a3a4bRoots p0a3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a3aMask : Word := 0x550055005500550055005500550055
abbrev p0a3aGoal : Word := targetWord &&& p0a3aMask
def p0a3aStock := projectDAGStock p0a3aMask sBase [1, 2, 4, 5, 6]
def p0a3aFact : Bound := (p0a3aMask,p0a3aStock,6,p0a3aGoal)
def p0a3aWitnesses := unpackWitnesses p0a3aStock [24626, 303188, 541746, 795698, 1057874]
def p0a3aCuts : List Bound := [p0a3a4bFact]
def p0a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3aData : Forest := fun _ => (0,0)
def p0a3aStates := dagTrace p0a3aMask p0a3aStock 5 p0a3aData
def p0a3aMoveCert : List (DagMoveRecord 256) := []
def p0a3aMoves := dagMoves p0a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aAutos : DagMovesOK p0a3aMask p0a3aGoal 256 p0a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3aSample : DagSample := (0,0)
def p0a3aTags : Nat → List DagSignals := fun _ => []
def p0a3aCheck := dagCheckNode p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) 0 p0a3aStates p0a3aMoves p0a3aLinks p0a3aSample p0a3aTags
def p0a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3aStock 5 token
  !dagAllowedRoot p0a3aWitnesses s.2.1 || dagLocal p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) s ||
  dagRef 0 p0a3aStates p0a3aMoves p0a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aRootAll_0 : treeBlock 0 32 p0a3aRootAt = true := by decide +kernel
theorem p0a3aRootAll : treeBlock 0 32 p0a3aRootAt = true := p0a3aRootAll_0
theorem p0a3aNodeAll : treeBlock 0 0 p0a3aCheck = true := rfl
theorem p0a3aRoots : dagCheckRoots p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) p0a3aWitnesses (dagRef 0 p0a3aStates p0a3aMoves p0a3aLinks 0) p0a3aStock 5 = true := p0a3aRootAll
theorem p0a3aKnown : Known p0a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aLower : Lower p0a3aMask p0a3aStock p0a3aGoal 6 := by
  apply lowerDag _ _ _ _ p0a3aAutos _ _ _ p0a3aKnown _ p0a3aRoots p0a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3b4aMask : Word := 0x5500000055000000550000005500
abbrev p0a3b4aGoal : Word := targetWord &&& p0a3b4aMask
def p0a3b4aStock := projectDAGStock p0a3b4aMask sBase [1, 2, 5, 6]
def p0a3b4aFact : Bound := (p0a3b4aMask,p0a3b4aStock,5,p0a3b4aGoal)
def p0a3b4aWitnesses := unpackWitnesses p0a3b4aStock [20522, 282668, 529450, 791626]
def p0a3b4aCuts : List Bound := []
def p0a3b4aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a3b4aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a3b4aStates := dagTrace p0a3b4aMask p0a3b4aStock 4 p0a3b4aData
def p0a3b4aMoveCert : List (DagMoveRecord 256) := []
def p0a3b4aMoves := dagMoves p0a3b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b4aAutos : DagMovesOK p0a3b4aMask p0a3b4aGoal 256 p0a3b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3b4aSample : DagSample := (0x161305428250389c4c160a0540a,6)
def p0a3b4aTags := dagTraceTags p0a3b4aMask 6 (dagTagBases p0a3b4aStock 0x912b09 0x33399d 6) 4 p0a3b4aData
def p0a3b4aCheck := dagCheckNode p0a3b4aMask p0a3b4aGoal none (dagKnownCloses p0a3b4aGoal p0a3b4aCuts) 1 p0a3b4aStates p0a3b4aMoves p0a3b4aLinks p0a3b4aSample p0a3b4aTags
def p0a3b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3b4aStock 4 token
  !dagAllowedRoot p0a3b4aWitnesses s.2.1 || dagLocal p0a3b4aMask p0a3b4aGoal none (dagKnownCloses p0a3b4aGoal p0a3b4aCuts) s ||
  dagRef 1 p0a3b4aStates p0a3b4aMoves p0a3b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b4aRootAll_0 : treeBlock 0 16 p0a3b4aRootAt = true := by decide +kernel
theorem p0a3b4aRootAll : treeBlock 0 16 p0a3b4aRootAt = true := p0a3b4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b4aNodeAll_0 : treeBlock 0 1 p0a3b4aCheck = true := by decide +kernel
theorem p0a3b4aNodeAll : treeBlock 0 1 p0a3b4aCheck = true := p0a3b4aNodeAll_0
theorem p0a3b4aRoots : dagCheckRoots p0a3b4aMask p0a3b4aGoal none (dagKnownCloses p0a3b4aGoal p0a3b4aCuts) p0a3b4aWitnesses (dagRef 1 p0a3b4aStates p0a3b4aMoves p0a3b4aLinks 0) p0a3b4aStock 4 = true := p0a3b4aRootAll
theorem p0a3b4aKnown : Known p0a3b4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b4aLower : Lower p0a3b4aMask p0a3b4aStock p0a3b4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3b4aAutos _ _ _ p0a3b4aKnown _ p0a3b4aRoots p0a3b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a4bMask : Word := 0x11110000111100001111000011110000
abbrev p0a1a4bGoal : Word := targetWord &&& p0a1a4bMask
def p0a1a4bStock := projectDAGStock p0a1a4bMask sBase [2, 3, 5, 6]
def p0a1a4bFact : Bound := (p0a1a4bMask,p0a1a4bStock,5,p0a1a4bGoal)
def p0a1a4bWitnesses := unpackWitnesses p0a1a4bStock [41044, 286776, 536632, 796756]
def p0a1a4bCuts : List Bound := []
def p0a1a4bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a4bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a4bStates := dagTrace p0a1a4bMask p0a1a4bStock 4 p0a1a4bData
def p0a1a4bMoveCert : List (DagMoveRecord 256) := []
def p0a1a4bMoves := dagMoves p0a1a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bAutos : DagMovesOK p0a1a4bMask p0a1a4bGoal 256 p0a1a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a4bSample : DagSample := (0xa8341c0d0701c2c06070182c140a814,7)
def p0a1a4bTags := dagTraceTags p0a1a4bMask 7 (dagTagBases p0a1a4bStock 0x580e71 0x96d1f41 7) 4 p0a1a4bData
def p0a1a4bCheck := dagCheckNode p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) 1 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks p0a1a4bSample p0a1a4bTags
def p0a1a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a4bStock 4 token
  !dagAllowedRoot p0a1a4bWitnesses s.2.1 || dagLocal p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) s ||
  dagRef 1 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bRootAll_0 : treeBlock 0 16 p0a1a4bRootAt = true := by decide +kernel
theorem p0a1a4bRootAll : treeBlock 0 16 p0a1a4bRootAt = true := p0a1a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bNodeAll_0 : treeBlock 0 1 p0a1a4bCheck = true := by decide +kernel
theorem p0a1a4bNodeAll : treeBlock 0 1 p0a1a4bCheck = true := p0a1a4bNodeAll_0
theorem p0a1a4bRoots : dagCheckRoots p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) p0a1a4bWitnesses (dagRef 1 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks 0) p0a1a4bStock 4 = true := p0a1a4bRootAll
theorem p0a1a4bKnown : Known p0a1a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bLower : Lower p0a1a4bMask p0a1a4bStock p0a1a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a4bAutos _ _ _ p0a1a4bKnown _ p0a1a4bRoots p0a1a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a4bMask : Word := 0x55550000555500005555000055550000
abbrev p0a4bGoal : Word := targetWord &&& p0a4bMask
def p0a4bStock := projectDAGStock p0a4bMask sBase [1, 2, 3, 5, 6]
def p0a4bFact : Bound := (p0a4bMask,p0a4bStock,6,p0a4bGoal)
def p0a4bWitnesses := unpackWitnesses p0a4bStock [24626, 303188, 548920, 795698, 1057874]
def p0a4bCuts : List Bound := [p0a1a4bFact]
def p0a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4bData : Forest := fun _ => (0,0)
def p0a4bStates := dagTrace p0a4bMask p0a4bStock 5 p0a4bData
def p0a4bMoveCert : List (DagMoveRecord 256) := []
def p0a4bMoves := dagMoves p0a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4bAutos : DagMovesOK p0a4bMask p0a4bGoal 256 p0a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a4bSample : DagSample := (0,0)
def p0a4bTags : Nat → List DagSignals := fun _ => []
def p0a4bCheck := dagCheckNode p0a4bMask p0a4bGoal none (dagKnownCloses p0a4bGoal p0a4bCuts) 0 p0a4bStates p0a4bMoves p0a4bLinks p0a4bSample p0a4bTags
def p0a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a4bStock 5 token
  !dagAllowedRoot p0a4bWitnesses s.2.1 || dagLocal p0a4bMask p0a4bGoal none (dagKnownCloses p0a4bGoal p0a4bCuts) s ||
  dagRef 0 p0a4bStates p0a4bMoves p0a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4bRootAll_0 : treeBlock 0 32 p0a4bRootAt = true := by decide +kernel
theorem p0a4bRootAll : treeBlock 0 32 p0a4bRootAt = true := p0a4bRootAll_0
theorem p0a4bNodeAll : treeBlock 0 0 p0a4bCheck = true := rfl
theorem p0a4bRoots : dagCheckRoots p0a4bMask p0a4bGoal none (dagKnownCloses p0a4bGoal p0a4bCuts) p0a4bWitnesses (dagRef 0 p0a4bStates p0a4bMoves p0a4bLinks 0) p0a4bStock 5 = true := p0a4bRootAll
theorem p0a4bKnown : Known p0a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4bLower : Lower p0a4bMask p0a4bStock p0a4bGoal 6 := by
  apply lowerDag _ _ _ _ p0a4bAutos _ _ _ p0a4bKnown _ p0a4bRoots p0a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a4aMask : Word := 0x5555000055550000555500005555
abbrev p0a4aGoal : Word := targetWord &&& p0a4aMask
def p0a4aStock := projectDAGStock p0a4aMask sBase [1, 2, 3, 5, 6]
def p0a4aFact : Bound := (p0a4aMask,p0a4aStock,6,p0a4aGoal)
def p0a4aWitnesses := unpackWitnesses p0a4aStock [20522, 282668, 541738, 791594, 1053770]
def p0a4aCuts : List Bound := [p0a3b4aFact]
def p0a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4aData : Forest := fun _ => (0,0)
def p0a4aStates := dagTrace p0a4aMask p0a4aStock 5 p0a4aData
def p0a4aMoveCert : List (DagMoveRecord 256) := []
def p0a4aMoves := dagMoves p0a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aAutos : DagMovesOK p0a4aMask p0a4aGoal 256 p0a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4aSample : DagSample := (0,0)
def p0a4aTags : Nat → List DagSignals := fun _ => []
def p0a4aCheck := dagCheckNode p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) 0 p0a4aStates p0a4aMoves p0a4aLinks p0a4aSample p0a4aTags
def p0a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4aStock 5 token
  !dagAllowedRoot p0a4aWitnesses s.2.1 || dagLocal p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) s ||
  dagRef 0 p0a4aStates p0a4aMoves p0a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aRootAll_0 : treeBlock 0 32 p0a4aRootAt = true := by decide +kernel
theorem p0a4aRootAll : treeBlock 0 32 p0a4aRootAt = true := p0a4aRootAll_0
theorem p0a4aNodeAll : treeBlock 0 0 p0a4aCheck = true := rfl
theorem p0a4aRoots : dagCheckRoots p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) p0a4aWitnesses (dagRef 0 p0a4aStates p0a4aMoves p0a4aLinks 0) p0a4aStock 5 = true := p0a4aRootAll
theorem p0a4aKnown : Known p0a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aLower : Lower p0a4aMask p0a4aStock p0a4aGoal 6 := by
  apply lowerDag _ _ _ _ p0a4aAutos _ _ _ p0a4aKnown _ p0a4aRoots p0a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0aMask : Word := 0x55555555555555555555555555555555
abbrev p0aGoal : Word := targetWord &&& p0aMask
def p0aStock := projectDAGStock p0aMask sBase [1, 2, 3, 4, 5, 6]
def p0aFact : Bound := (p0aMask,p0aStock,11,p0aGoal)
def p0aWitnesses := unpackWitnesses p0aStock [20522, 282668, 541738, 803890, 1053738, 1315914]
def p0aCuts : List Bound := [p0a2bFact, p0a1aFact, p0a5bFact, p0a6bFact, p0a2aFact, p0a5aFact, p0a3bFact, p0a1a3bFact, p0a6aFact, p0a3aFact, p0a2a5aFact, p0a3b4aFact, p0a2a6aFact, p0a4bFact, p0a1a5bFact, p0a4aFact, p0a1a6bFact, p0a1a4bFact, p0a3a4bFact, p0a5b6aFact, p0a5a6bFact, p0a5b6bFact]
def p0aLinks : DagLinks := dagLookupLinks 0xdd00dd00dd00dce1dcc1dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dcc0dca1dc81dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc80dc42dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc40dc21dc01dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dc00dbe1dbe0dbe0dbc1dbc0dbc0dbc0dbc0dbc0dbc0dbc0db44db40db40db40db40db40db40db40db40db21db01db00dae1daa2daa0da81da80da23d9e2d9c1d9a1d943d940d940d940d940d921d901d8e1d8e0d8c1d882d842d840d7e3d7e0d783d780d723d701d6e1d6c1d6a1d681d661d641d621d620d620d601d5e1d5e0d5c1d5a1d581d580d523d501d4e1d4c1d4a1d4a0d3a8d3a0d2a8d205d200d200d1c2d0c8d025cf85cea7cea0cea0cea0cea0cea0ce81ce80ce80ce80ce80ce80ce61ce41ce21ce01cd65cd60cd60cd60cd60cd60cd60cce4ccc1ccc0ccc0ccc0cc44cc40cbc4cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cbc0cb63cb60cb60cb60cb60cb60cb03caa3caa0caa0caa0caa0caa0caa0ca62ca22ca01c9e1c9a2c962c941c921c901c8e1c8c1c8c0c8a1c881c788c761c760c760c760c741c721c720c720c720c6c3c663c660c5e4c5e0c5e0c5e0c5e0c5e0c5a2c581c561c560c522c520c520c520c520c520c520c520c520c520c520c520c520c520c520c520c520c501c4e1c4c1c4a1c4a0c4a0c462c460c460c460c460c460c460c441c421c420c420c401c400c3e1c3c1c3a1c3a0c3a0c381c342c321c320c2a4c281c280c280c280c280c280c280c280c242c240c240c221c201c200c200c1e1c1c1c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1c0c1a1c1a0c181c180c180c123c0c3c0a1c081c061c022bfe2bf45bee3bea2be81be80be61be41be21be20be20bde2bdc1bda1bda0bd24bd01bcc2bc63bc60bc60bc41bc40bc02bc00bbc2bbc0bbc0bba1bb43bb21bb01bb00bb00baa3ba81ba61ba41ba21ba20ba20b985b980b980b980b980b961b941b902b900b8c2b8a1b8a0b8a0b843b840b802b7e1b7c1b7a1b762b741b6e3b6e0b6e0b6e0b6c1b682b680b680b661b641b621b620b601b600b5e1b5c1b5c0b5c0b5a1b5a0b581b580b580b561b522b501b4a3b4a0b4a0b4a0b4a0b443b440b3e3b3e0b3e0b3e0b3c1b3a1b3a0b3a0b3a0b343b340b340b340b321b301b2e1b2e0b2e0b2e0b2e0b2e0b2e0b283b280b223b220b220b220b1a4b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b1a0b143b0e3b0e0b083b061b060b060b003b000b000b000b000b000b000b000b000afc2afa1af62af22adcbadc0ad44ad40ace3ab8bab80aa2ba9c3a963a903a8a3a843a70aa6a3a56aa560a560a4c5a463a460a403a3e1a3e0a383a380a323a2c3a2c0a244a06fa0609e8f9e429d869d049cc29c069b849b049a279a019984990497e9978395ed95c1942d934792c4924491a5910590c290068e6d8c708b0b8b0089ab890588a3884387678687862385c38563842a83c3828a822381c381257fac7fa07fa07f057ea37ea07e437e217e207e207dc37dc07d827d807d237d207d207ca47ca07c437c407c027c007ba37ba07ba07b247ae27aa27aa07a2479e279a279a0792477ea76aa752c738d71906fed6e6c6ccd6ba96b816b426b216b206b206b016ac26aa16aa06aa069896980684a684067a5670566e166836680668066046508648463c663a163a063a063a0620d61c26182614260a5606260225f665e2a5e205d095c465c215c205b855ae55a83598859235920592058a458245820580158005800566d55a6550554c25482544253a553625322526651875142506750034fc24f064dca4d824d234c854b694aa6496a48e448644841480247e147e047e0474546e3464546214601452744a4442443c343a143814323422841e240e840a240623f683d8f3d423d023c273aea39e8380f37c237823742370235ca354434c434823404328c314a2fcc2ee72e072bb3285b27672687233b20761e131abb192c17ac16a815a813cf132512850f790e870b790a87089007e5066c03b6003c0001 0xcf40219e98d33c192676624ce92819c80433931e672c3cb90639718c73117a2620c38b8926b6324b2e118e5c031cccc6919c3d233219e662348ce1e899bb0e30f18a66ef48cc06799b0c733518e66cf44cd5871870c532f19e65c33ccb46619a0c53317a465e63cccde919718f3337a2664c38c3462998bd133061c618314cbde899730e32d18a616620ca4c699418d32731a642328c806518f0ca31d19465831ccac639960c732b18e65431ccb1e8995b0e32a18a5b631cb686396c8c72d818e652f44ca187192a4b32131b63c635c54c418d8cab0a18a652f44c9d8719224b32031b63a635c50c418d0cab0918a650f44c9d87191a4b319195610314c60651930033257a2648c38c8d2598f98ab1c314e26620c1c629910037217a2640c38c7c6298b804b0600463cf44c758718e18831600f60a008c6de898d30e319496630314c5c0558b00a7120045ae31cc08c418a98d31431a5ac31cc55e898a30e31331062431ec0462988bd130061c5aa935b052596a0c73117a25fec38b4d26b6024b3117a25fcc38b4926b5fa4b3107a2600c38af9259883d12ff61c57a92cc41e897f30e2bc49661ef48c3467987bd230c19e61c01cc2cc6186b1230c61e61692cc08c418518a309314610628c18639828c73030085f8010c29e8984b0e30849660e620c18655828ca70118a60801ec0c0218118c301314600f44bfd8715d24b3007a25fcc38ae52597fbd12fe61c57092cbecc557da4b2b518a5fa330bf00397da4b2b418a5e2328bc0651770ca2ed1945a231db30629760c72eb18e5f4620be0c697d0072f518e5f0620be4c417b8c52f63105f092cbdcc637b1882f51955ea008b4063b658c52f119a5e0334bb8669768cd2ec1945d6328bd129179a4c2cf0085e8f48bc8c79670042cd0085e6c48bc927978a4f2ee31a5e093cbb4c6978bd12f061c586620bbc03d760022ee7a25dac38bac0117618c2eb1945d4620ba80397318d2e519a5d292cba0629739882e63105d093db9d259731882e518f5ca008b89e896ab0e2e44965c6620b50629718cd2e27a25a6c38b89e896930e2e11945c292cb80c416b8c52df31e5bc63cb7de896f30e2dd18a5b6328b686516c8ca2dc00c5b6f44b698716ca4b2d83105ac314b5c6516b0ca2d57a25a6c38b55e896930e2d41945a6f44b49871651882d131059e01eb3403968b122d061e5a0c38b3806d6680a2cf62459c63cb34c61648032ca49a58e630ad46515a0ca2cc310598c48b2d87965b0e2ca49659492cb1d259648c72c800e58e92cb19e8960b0e2be49658cf44b018715ea4b2c67a257ec38af1259628cf2c419e58af44b118715d8c52c3006584010b0802160bd12c061c57492cb05e895fb0e2b9496580f44afd8715c24b2b6312d7cf44af58715d24b2be7a2578c38ae52595ebd12bc61c57092caec6615d3d12b961c57092cad92595a8c52b700e56c92cad06295aa4b2b4310562f45aa1e894eb10e8061fcbcc3992587114a4b1ef321b8e637648c52a59882b361c56092c920c40c88042b261c55e92c91cc4158c94292620cfec3d9198711424b1e8320b20629528c41570cdaac19955431eac64a148b1067e61ec8ac3889d258f399058f314a92620ab466d558ccaa918f56033563863aa40c52af19ab1a31d51c629574942ad7a244c314ab24a155bd1225310555250aa5e89121882a87a24bac3991187111a4b1c631bb18629518c41538cdea5199d4631f90d258c58c754518a550f449718732130e22249638a637628c52a21882a619bd48333a8863f53c942a67a244262062463aa18c52a5928548f4488125951c942a27a243e92c879259508ca58818ea84314a858715024b25b31053e32961c63aa08c529f61c53c92c968c40c300429d928532f49a55e894930e27d4994f69319652594718fa1d31037e341a2467cf18cd5b9194b0a31d5006294ec9429c7a4d28f44a458713e24ca7a498cb092ca34c7d0e1881be1a0d1033e78866adc0ca58418ea7e314a61e914380f29c928534f4aa5de914db0e21b18a50c03ca412592b988183008a7c008a69ea94280f299928530f4aa5de914b30e21a18a50803ca3d2592b188182008a7a008a564a14a3d1219310526010a4a4a148bd129062451ec3ca2cc610c18828119850603ca3a4a146bd128c18a504030a2d2592a98828a008a78008a264a1443d128762550cc48a1587d4230f283198d0433085c62940a4b25431042c314a024a13fbd127d6214f6c4194d8713ca4b27731542a6209d0655378ca66a19430031d4e8629348072809284fcf449f18853d31065261c4f092c9d8c550a1882731954dc3299a0650bf8c753918a4ff2509f9e890998826d194cce3285f863a9c0c527d9284f8f448486293100727b9284f4f44844629308072799284f0f44840c40be8c753718a4ef2509d9e893a80467000826c0089d4638be0042749284e6f449c92593880aa7000841e0089be4a1373d126d61c4d892c944c41358caa0e18a3ea04a7c807cbd80457a0082c800e584011353d126961fcd0c3899d2593318fe65319cc862198cc41310caa61194ca03148e807f1a00ce6000f4be01b8340112f49425d7a24b2c4294d87d05a4b1b731aaf26294d0c41278d0a4d19f49631e97a4a12e3d12586214a4c3e829258db18d578314a66620938685260cfa4a18f4bb250971e8904a4b177314a6462096c652bb0c753118a4b43295d463a980c52599284b0f4495d8912b30f25531841062095066129c942527a240e620944653280ca17418ea5e31493e4a1273d120618a49b250931e890298824b928494f44810c4124bd124661cc88c3880d258f098dd73314a5c62090466f1f8cce3d18fc8692c5c863a968c52497a248ac399098710124b1e031bae26294b0c41200cde3e199c7831f920652b80c752b18a48e3295bc63a950c524692848af44805258b718a529310488f4490d87f2130e23949fc66933801258f998fdf0319ada629588c4eb0188528310483250901e88ff98816c18ea4e3148fe4a11f3d11fe49647b2508f1e88fea4b1fc496472c388e063a930c523b1944740288e58711b8c752518a470c388dd2591b1881de01b466c388c863a920c52351944680288cd871188c752318a464c388c5259181881b401545e31d488629170c752118a45ec388b92591698815f00445831d480629158c751f18a458c388ad2591518815e004452f448a187311b0e21d49bc2a93382d25b01a4b1dd31bb6662b478c4114bd122761cc44c3887126f0a24ce0a496c0492c770c6ed918ad1d31045125089de890c24d613498c0292c764c6ae918c51c3103f631e89805512809a2400f446f4488987104a4b60049636262b674c4eae98851b3103f431e88405710009e1f00fc3c01b8764a10e3d121b624c34c3d8658710c24b212313422625820c40d78cd61719942c33075c652d60c751a18a3f20128564a10a3d121361c42493684526b03a4b21031041e31e83863b068c711918a41801e7e002505c9420a7a2412c3882126d03a4c9ab314b38625460c40fb8c7a0601b40a03281003d01bd120261c40292d801258eb18add1313ab862145cc40fb0c79ff015bfc0277f403efe006dfb496bf492c7e4c56fc189df7310bec620754056d5007d0b0043e6c387d4650fa00a1f361c3e0c387c8650f880a1f061c3df2507a9e88f430e1bf4a0bca93d78d26af0a4b1dd31034832a7be4a0f73d25e97a23cec386f9282f224f5e249abc092c770c40d18ca9ee9283d6f4a7b589af630e1db18a3cc92c77cc40d4807d6b008ab60087adea8f54941e97a23b46207a24a0f3bd11e66243b26207964a0f23d11d818a34a02969c03ad100716a008ab400878e4a0f13d11d718a34201c7864a0f03d11df6243ac6205a463aac8c51de0083bb250771e88edb125da61c3b292c6bcc6aec18c5d7314bac62074064cd00c795818a3aa012749258e68cd1d14963a801073c068e98071d261c3a292c740c6ce70ca9c91943a0314720038e78c65ce18a39a92c730c62e59881ca18db92314720054e3c941c67a2388c496fd884deb0f9bb61c3729426dd258d99881a41a138f250715e88df3109bc61f374c386e1284db24b1b231034634271a4a0e2bd11c061e3626205a063aab8c51c362438925070d894e12535c1496360314701870da9881a801bace011558010dfc941be7a235e3146f64a0de3d11ae18a34c03569c052d100a166008aaa0086ee4a0dd3d11ad3103732506e1e88d60c51a101436f2506d9e88daa4f1ab3103680106ce4a0d93d11b161c36093d6bd26cd724c9ad4963586366acc40d00cd99b18d2a83146a8024d4bd51a84a434e93c699260d298f16500834925068de88d118c1a1194340008675258cf80419c49632c334668080cf00719d61c33892c66cc54cc8cd99419a33631464c068cd0c959918a33093d65d258cb188195193b2831464c03cc93d119061cb18c3861526ec024cd79496ae692c62d258b91881927a231ec39629870c224dd7f499af092d5c5258c730e170310322028635870b798819092831ef44639894c6b0f97e498adc92c631e88c5b0fd8a61c31093f61d266bba4b56d4962d032b54c628c480ad8861c2ec92c61d870baa4b18600e30b250611e88c1b1218261e3023306024a0bfbd117e61c2e892c5f4c40be00797b00eaf401c548010bcc941787a22eec385d9294baa4f9744992e6f445c987eb8b0e17049fade9335b925ab6a4b169195aa23145b0056b5b1216a318ad262059403cb430e16749e2cc93259406cb130e1641942c6028589870b030e15d4962ae63654cc50a70c91611942a431c534030b030e15c4962b2636544c50a60c915f18e2bc31c575870ae24b15831b2a862a540664a78c990b00e2b6c48568c62ac98815818a2aec38559278aaa4c95418a2a692c548c4ea898815031029e620539258a6989d4c310296f44529872a330e14049ba749334d125a9724b11e31028a92c4b4c40a5bd114961ca88c384fd26e9ca4cd33496a5892c474c40a430e12b31028ec384a8c40a54941497a2290c4a51d87c9c24c529496244631470c40a33d114561fa88c3850927ea0a4cd32496a5092c498c7e9218cd20313a3662045064e880c6d0e18ca8602b50987098a4b14161c26092c5024a09fbd113e62427ac3c4f06608d0c513b0182752504e5e889c30e12f49626e6204d863c8c8c513500f22201943401a9a4941337a2264c384c52949824f92f49923e625460c40973d112d61fa58c384ad27e9524cd29496a5092c494c7e9198cd21313a2e62045864e878c6d0c18ca4e02b49987092a4b12461c24692c48987090a4b12061c23e92c479e888eb0e11c496a3692c468c568c989d18310a2e62045464e898c6d1649622a62044864c8880991461c2266204486648880c91061c21e92c43925886989d0c310216008429e8882b0e4fd61c1d89373712666824b4c549613862022466e378cac5218e86431441125a7e24b0eb3159b662733cc42621880880158dc01f1440221880210a7a2206c393ed8707524dcda49999c92d30d2584d98808719b8da32b14063a180c510261c212629308c404080dd0801489e0110bc01080b0e10731498262020006e8300a44e00885c0084164a0823d2d037a2204c4a40587c7124d4d949898092c2d8c965698fca43189346201fc66a3b0cc44d18e85a3144000547f8098fe0091faf443f187e7db0e0f249f9de93333525a5fa4b0b531f958633280c4e4c98809319f91c3331b06562c8c9c4c18e88631b0f862a160c50fa01f9f20333e00567b809cf600d9ea0133d001e798024f261c19892c3c4c6c3200acf000e8960110ac01077b0e0cb4961dc63618c0567680744a0088540083b24a075bd2cea7a21d2c4b3a189273b120e661f9cac3d39187871b0e0e24961b062635cc4a651880b41a595633f384666700cc8df19813031419c06a6f00c8dd0180fa02918803a248044290041b925036de966d3d10d961c1b093635d26a64a4b0d631016634b2a867e6a8c789718a12404b23407e6a007cd300f1a401d3440382400444200787a0090a0010684940cf7a599cf44335870662528cb49f19493632526459192ca931f93e625258c40308ca45819288e31d09c6286400d8c701918c012315e886230fcc361c18493f3052666024b4bf49616263f2a0c6651989c9531012233f2306663e0cac7519388c31d1046361e0c542618a17c03f2f40665e00acbb01397401b2e40265c003cb700496cc392d58705a24dcb349996492d2c5258580cd8af1950f60371800565700442500415ac392b187055a4dcaa49995292d2a1258538cd8a61950f403717c05652804424004148c3828d258510ca87801b8ae0272840221d802423004140c3827d2584f0cd8740198ba02b2740221d002422004138f4426d8704d24b49949613062b25cc4e4b1884953100ee32b1cc64e2e0c7c5618d8723150846284a00489361c1249332452584800d88f01511cc382352664624b08b01b11402a2264a0443d2c877a210cc4b2158924231208361f904c382052964024fc7f4960ce6351f8c623e98a47c3100f634b1e867e3c8ccc781938ee3141c804c2d807c5a00f08a0110e00103b30e0754960e86271ccc40390cd8710150e00281be4a0373d2c6d7a20d8c381ad2963524fc6949e8d093c19d26c3324c8654960c864b18cc7e3118d8613100c034b17c67e2f0c9c5d18d8b831416c06e2d00d85500d0880110dc0102cb0e0584960ae633158c402a8ca85401b0a6034149e8828b0fc5061c09e93f13926626a4b44c49609663f128c662498ac4831388e621118c402280ac4400f86c00810d8702124cc414960800360fc0541f30e03d49987892c0ecc661d189c393100703360dc6541b0c70350190680260cc030193d103161f860c380bd27e1724cc2d49685892c0acc7e1518cc2931585062709cc421318802519f84833308c64e110c6c2118a04002707c0360f003c1d006838f4406d87e0d30e01949f83093305d25a0b24b01531f82863304cc5609189c1131082062003c67e070ccc0d19381831b02c6280500fc0901981002b01c04e03007c0500d80801100c01e0100240100400003f 16 5 13 10 0 6
def p0aData : Forest := fun i => decodeNode 10 23 0xc699d0c931831262e940bd587967bd12987a452ef44a518714a0c528b7a250ec38a1de8942b0e2857a2506c38a0c62941bd127161c4e23149c5e8934bd126861c4d000c995e893230e2644964c800d991e8931b0e26318a4c6f44989871311882627a24c2c38985259308c52610154c2029985e8928b0e2513104a231e945e8921bd12237a443601c8698910c30f21849642ef448398710724b20e31041c32a83865307007a0e00841a630824c51043d12037a2402c38804660fd0071f94963ee01c748c40e6a4b1ca318b94620728010e4bd21a962434e93c699e88d1b0e1a300f346f44689870d118c1a119434201c679258cca4f59549632a620654010ca24b19219a31ef4462d258c39881877a2304c38608628c100617e7a22f6c385ed258bd98817b1942ec3285d5e88b90ca1717a22dcc385b9890b530e1686242cc63c598c60b331215a61c2ae92c548638a700714e49629af44515e889e30e13c0062700104d9e8896bd112961c252f44479e888e30e11c198236f444618708c24b11800e21c92c4352588618810c61c212c3841e4a0820cd50319aa05250405e8880c941007a22012503fde887fbd10fc9281f2f443e64a07c3d10f89281ecf443d987078a4b0f161c1dc92c3ba4a075c940e961c1d2f5439e4a0733d28e67a41ccc3839a4a0723d10e40081c925038de8871b120e361e1c7250385e88708c50e14961c00113824a06fbd10df6251bec4837d87c6fb0f0df1989be33037d2586f4940db9281b4f4436a4a06cbd10d99281b0f443624a06bbd10d79281acf443586386ac940d47a21a892c3500546a0040d49281a6f4434d87069a4b0d31951a6f4434987e6930e0d24961a463f348c66691884d23101a432a348652690078d200d9a525033e4a0673d10ce19499a3293324a065bd10cb624196c3c32cc60658cc0cb928194f44328652650ca0ca928192f443264a0643d10c892818ef4431de88620ca4c3194985250305e8860bd10c061f980c383024a05ebd10bd928178f442f24a05d3d10ba1941680282d18705930e0af49615e6202bc6505580a0ab61c152c38299258531880a661c14492c288c405130e09e49613c620279e884e49409b7a213602a26c04c4d80789b7a2134c382680564d009c9a00f93401b26a4a04cbd1099624932c3d2658704ca4b0991991323302664a04c3d109861c13093626126a4c18809818f13031d2606384c00789892812ef4425d8704ba4d89749912e03625c0644b8078977a212cc3825925a4b24b09601592c02725803e4b006c9649692a92c254c564a989c9531092a6202546504980a09361c1243282380504730e08d92811125021989a4330e0867aa10925020de8841c940807a2100c482024a03fbd107f9280fcf441fa4a03ebd107d6240fa0101f24a03c3d10786248f0c381e12583c18c4783148f06201e00243c00407600e0eac381d12583a0c507318c8e43141c92583898c4713100e231b1c46283880a8719280dd2501b5e8836c9406a6250d494d1a92583530e0699280d0f441a24a033bd10679280ccf4419a4a031bd10639280c4f44189278310040609280baf441758702ea4f45d49b0ba9321752582e98d85d3100ba012175ea82e25205c49e0b8930170c782e49405b7a20b663016c6502d80205b0080b401c1618702ba4b05718a0ac3251546282aa4f4544960a862015064e2a0c505400f0a8f441440502849404e7a209cc4a13987c273d104d61f89ac3813405626b0e04c61c09601c12e4a0253d104a624094c3c128660254940497a2092c38124c402480784900e89201c1264a0243d104861c09094a12127c2424c8487a208ec3f11d87023a4fc4749988e92d11d2582380ac4762408c631118c402330e04549e08a93211406c228ca043014086c381086501f30e03d18e07831c0ed8701d24b03a6240726310e4c401c8c503961c07093c0e12641c0c503849606e6270dcc401b98803631006a92c0d0c4e1a1880347a20632500b9e881731282e61f05cf440b587e16b0e02d01585ac380b187015c9402a7a2054c480a9878150cc02a0180552500a5e8814b0e02931005231e0a403c14c940287a2050c380a12941424f828499050f4409d87e13b0e02749f84e93309d25a13a4b02701584ec380992581330e02549604ac380912581230e023496046f440898701124b42249604462b088c4e1118842231004492c084c4010b0e0203100403320800641030e01f49603e92c078c4e0f18801e00403cf4406cc520d00a41a3148320290664a00c3d2c187a2030c4a06187c0c00a818013030012061e880bb0fc1761c02e03f05c0660b80ac1701382e01b05c0260b803c1700482ec38058c6c0b00741661c02a63605403a0ac940147a5828f440518960a312414624028c3f05187a0a30f01461c02892c0506660a0cc8141980280320500600a4940137a5826f4404d87009a4d81349a82662004c63c09807c1300f02601d04c03809c940127a5824f440498700925281249f0249360492640900d812019024012049e8808b0fc1161c02293f04526608a4b41149602203f0440660880ac1101382201b04402608803c11004822c390418700824dc1049982092d041258080cd81019502001104187207b0e00f49b81e93303d25a07a4b00f19b01e32a03c02207b0e00e49601c32a0380220730e00d49601a33603402206bd100c61c01892d0312580618ac0c313818621030c400600480c61c01693302d2580580d80b015016c380292660524b00a01b01402a02a4a004bd2c097a2012c4b02589204b1200961f812c3802529604a4fc09496012631024c52049880091a581233f024666048c9c0918a012c3802125804189c083100103360200540400a00892800ef4b01de8803b0e0074a580e93f01d27a03a4f00749b00e93201d25803992c0731f80e63601cc40038d2c0719f80e32701c636038c500701b80e03601d8700324b00631980c6200186540300d80601a00cf4401587e02b0e00549f80a93301525a02a4b00531f80a633014c5602989c0531080a62001405602807c0561c0089330112580200d804015008c3800d26601a4b00331980662700cc40018cd80319500631c00c0640180980300c006f4400987e0130e00249f80493300925a0124b00231f804633008c5601189c0231080462000867e010ccc0219380431b00862801009c0200d80400f00801a013d100161f802c3800527e00a4cc0149680292c004c7e0098cc01315802627004c420098800119f80233300464e008c6c0118a00203f0040660080ac0101380201f004036008044010078020090040100080fc00 i
def p0aStates := dagTrace p0aMask p0aStock 10 p0aData
def p0aMoveCert : List (DagMoveRecord 256) := []
def p0aMoves := dagMoves p0aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aAutos : DagMovesOK p0aMask p0aGoal 256 p0aMoves := dagMovesOfCheck (by decide +kernel)
def p0aSample : DagSample := (0x15038a83425008dc662c1a0e86615088dc6827070944027108a81629058b8501c0689c6619098ac422e030781c270285826351a070683a140b0701c0d0f8682a118944c2b118a450361a05c262a130a4123619064123a190bc1e1b0986c3436130944835188e834160a0741a,48)
def p0aTags := dagTraceTags p0aMask 48 (dagTagBases p0aStock 0x1d6543dfaa385f018770cace409e10e1154589823b14a133d499b42e6be4b63bcc0a5589 0x7dfd6adfbb3c970297b0ceef4c1ef1fb37c5bbe73f74c93b55b57c9aebe6b3e9ca0755d9 48) 10 p0aData
def p0aCheck := dagCheckNode p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) 830 p0aStates p0aMoves p0aLinks p0aSample p0aTags
def p0aRootAt (token : Nat) : Bool :=
  let s := rootState p0aStock 10 token
  !dagAllowedRoot p0aWitnesses s.2.1 || dagLocal p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) s ||
  dagRef 830 p0aStates p0aMoves p0aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_0 : treeBlock 0 64 p0aRootAt = true := by decide +kernel
theorem p0aRootAll : treeBlock 0 64 p0aRootAt = true := p0aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_0 : treeBlock 0 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_16 : treeBlock 16 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_32 : treeBlock 32 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_48 : treeBlock 48 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_64 : treeBlock 64 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_80 : treeBlock 80 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_96 : treeBlock 96 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_112 : treeBlock 112 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_128 : treeBlock 128 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_144 : treeBlock 144 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_160 : treeBlock 160 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_176 : treeBlock 176 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_192 : treeBlock 192 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_208 : treeBlock 208 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_224 : treeBlock 224 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_240 : treeBlock 240 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_256 : treeBlock 256 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_272 : treeBlock 272 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_288 : treeBlock 288 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_304 : treeBlock 304 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_320 : treeBlock 320 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_336 : treeBlock 336 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_352 : treeBlock 352 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_368 : treeBlock 368 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_384 : treeBlock 384 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_400 : treeBlock 400 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_416 : treeBlock 416 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_432 : treeBlock 432 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_448 : treeBlock 448 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_464 : treeBlock 464 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_480 : treeBlock 480 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_496 : treeBlock 496 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_512 : treeBlock 512 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_528 : treeBlock 528 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_544 : treeBlock 544 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_560 : treeBlock 560 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_576 : treeBlock 576 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_592 : treeBlock 592 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_608 : treeBlock 608 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_624 : treeBlock 624 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_640 : treeBlock 640 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_656 : treeBlock 656 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_672 : treeBlock 672 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_688 : treeBlock 688 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_704 : treeBlock 704 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_720 : treeBlock 720 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_736 : treeBlock 736 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_752 : treeBlock 752 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_768 : treeBlock 768 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_784 : treeBlock 784 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_800 : treeBlock 800 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_816 : treeBlock 816 14 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_0 : treeBlock 0 32 p0aCheck = true := @treeBlock_merge 0 16 16 p0aCheck p0aNodeAll_0 p0aNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_32 : treeBlock 32 32 p0aCheck = true := @treeBlock_merge 32 16 16 p0aCheck p0aNodeAll_32 p0aNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_64 : treeBlock 64 32 p0aCheck = true := @treeBlock_merge 64 16 16 p0aCheck p0aNodeAll_64 p0aNodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_96 : treeBlock 96 32 p0aCheck = true := @treeBlock_merge 96 16 16 p0aCheck p0aNodeAll_96 p0aNodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_128 : treeBlock 128 32 p0aCheck = true := @treeBlock_merge 128 16 16 p0aCheck p0aNodeAll_128 p0aNodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_160 : treeBlock 160 32 p0aCheck = true := @treeBlock_merge 160 16 16 p0aCheck p0aNodeAll_160 p0aNodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_192 : treeBlock 192 32 p0aCheck = true := @treeBlock_merge 192 16 16 p0aCheck p0aNodeAll_192 p0aNodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_224 : treeBlock 224 32 p0aCheck = true := @treeBlock_merge 224 16 16 p0aCheck p0aNodeAll_224 p0aNodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_256 : treeBlock 256 32 p0aCheck = true := @treeBlock_merge 256 16 16 p0aCheck p0aNodeAll_256 p0aNodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_288 : treeBlock 288 32 p0aCheck = true := @treeBlock_merge 288 16 16 p0aCheck p0aNodeAll_288 p0aNodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_320 : treeBlock 320 32 p0aCheck = true := @treeBlock_merge 320 16 16 p0aCheck p0aNodeAll_320 p0aNodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_352 : treeBlock 352 32 p0aCheck = true := @treeBlock_merge 352 16 16 p0aCheck p0aNodeAll_352 p0aNodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_384 : treeBlock 384 32 p0aCheck = true := @treeBlock_merge 384 16 16 p0aCheck p0aNodeAll_384 p0aNodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_416 : treeBlock 416 32 p0aCheck = true := @treeBlock_merge 416 16 16 p0aCheck p0aNodeAll_416 p0aNodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_448 : treeBlock 448 32 p0aCheck = true := @treeBlock_merge 448 16 16 p0aCheck p0aNodeAll_448 p0aNodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_480 : treeBlock 480 32 p0aCheck = true := @treeBlock_merge 480 16 16 p0aCheck p0aNodeAll_480 p0aNodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_512 : treeBlock 512 32 p0aCheck = true := @treeBlock_merge 512 16 16 p0aCheck p0aNodeAll_512 p0aNodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_544 : treeBlock 544 32 p0aCheck = true := @treeBlock_merge 544 16 16 p0aCheck p0aNodeAll_544 p0aNodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_576 : treeBlock 576 32 p0aCheck = true := @treeBlock_merge 576 16 16 p0aCheck p0aNodeAll_576 p0aNodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_608 : treeBlock 608 32 p0aCheck = true := @treeBlock_merge 608 16 16 p0aCheck p0aNodeAll_608 p0aNodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_640 : treeBlock 640 32 p0aCheck = true := @treeBlock_merge 640 16 16 p0aCheck p0aNodeAll_640 p0aNodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_672 : treeBlock 672 32 p0aCheck = true := @treeBlock_merge 672 16 16 p0aCheck p0aNodeAll_672 p0aNodeAll_688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_704 : treeBlock 704 32 p0aCheck = true := @treeBlock_merge 704 16 16 p0aCheck p0aNodeAll_704 p0aNodeAll_720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_736 : treeBlock 736 32 p0aCheck = true := @treeBlock_merge 736 16 16 p0aCheck p0aNodeAll_736 p0aNodeAll_752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_768 : treeBlock 768 32 p0aCheck = true := @treeBlock_merge 768 16 16 p0aCheck p0aNodeAll_768 p0aNodeAll_784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_800 : treeBlock 800 30 p0aCheck = true := @treeBlock_merge 800 16 14 p0aCheck p0aNodeAll_800 p0aNodeAll_816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_0 : treeBlock 0 64 p0aCheck = true := @treeBlock_merge 0 32 32 p0aCheck p0aNodeAll_m1_0 p0aNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_64 : treeBlock 64 64 p0aCheck = true := @treeBlock_merge 64 32 32 p0aCheck p0aNodeAll_m1_64 p0aNodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_128 : treeBlock 128 64 p0aCheck = true := @treeBlock_merge 128 32 32 p0aCheck p0aNodeAll_m1_128 p0aNodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_192 : treeBlock 192 64 p0aCheck = true := @treeBlock_merge 192 32 32 p0aCheck p0aNodeAll_m1_192 p0aNodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_256 : treeBlock 256 64 p0aCheck = true := @treeBlock_merge 256 32 32 p0aCheck p0aNodeAll_m1_256 p0aNodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_320 : treeBlock 320 64 p0aCheck = true := @treeBlock_merge 320 32 32 p0aCheck p0aNodeAll_m1_320 p0aNodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_384 : treeBlock 384 64 p0aCheck = true := @treeBlock_merge 384 32 32 p0aCheck p0aNodeAll_m1_384 p0aNodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_448 : treeBlock 448 64 p0aCheck = true := @treeBlock_merge 448 32 32 p0aCheck p0aNodeAll_m1_448 p0aNodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_512 : treeBlock 512 64 p0aCheck = true := @treeBlock_merge 512 32 32 p0aCheck p0aNodeAll_m1_512 p0aNodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_576 : treeBlock 576 64 p0aCheck = true := @treeBlock_merge 576 32 32 p0aCheck p0aNodeAll_m1_576 p0aNodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_640 : treeBlock 640 64 p0aCheck = true := @treeBlock_merge 640 32 32 p0aCheck p0aNodeAll_m1_640 p0aNodeAll_m1_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_704 : treeBlock 704 64 p0aCheck = true := @treeBlock_merge 704 32 32 p0aCheck p0aNodeAll_m1_704 p0aNodeAll_m1_736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_768 : treeBlock 768 62 p0aCheck = true := @treeBlock_merge 768 32 30 p0aCheck p0aNodeAll_m1_768 p0aNodeAll_m1_800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_0 : treeBlock 0 128 p0aCheck = true := @treeBlock_merge 0 64 64 p0aCheck p0aNodeAll_m2_0 p0aNodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_128 : treeBlock 128 128 p0aCheck = true := @treeBlock_merge 128 64 64 p0aCheck p0aNodeAll_m2_128 p0aNodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_256 : treeBlock 256 128 p0aCheck = true := @treeBlock_merge 256 64 64 p0aCheck p0aNodeAll_m2_256 p0aNodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_384 : treeBlock 384 128 p0aCheck = true := @treeBlock_merge 384 64 64 p0aCheck p0aNodeAll_m2_384 p0aNodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_512 : treeBlock 512 128 p0aCheck = true := @treeBlock_merge 512 64 64 p0aCheck p0aNodeAll_m2_512 p0aNodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m3_640 : treeBlock 640 128 p0aCheck = true := @treeBlock_merge 640 64 64 p0aCheck p0aNodeAll_m2_640 p0aNodeAll_m2_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m4_0 : treeBlock 0 256 p0aCheck = true := @treeBlock_merge 0 128 128 p0aCheck p0aNodeAll_m3_0 p0aNodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m4_256 : treeBlock 256 256 p0aCheck = true := @treeBlock_merge 256 128 128 p0aCheck p0aNodeAll_m3_256 p0aNodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m4_512 : treeBlock 512 256 p0aCheck = true := @treeBlock_merge 512 128 128 p0aCheck p0aNodeAll_m3_512 p0aNodeAll_m3_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m5_0 : treeBlock 0 512 p0aCheck = true := @treeBlock_merge 0 256 256 p0aCheck p0aNodeAll_m4_0 p0aNodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m5_512 : treeBlock 512 318 p0aCheck = true := @treeBlock_merge 512 256 62 p0aCheck p0aNodeAll_m4_512 p0aNodeAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m6_0 : treeBlock 0 830 p0aCheck = true := @treeBlock_merge 0 512 318 p0aCheck p0aNodeAll_m5_0 p0aNodeAll_m5_512
theorem p0aNodeAll : treeBlock 0 830 p0aCheck = true := p0aNodeAll_m6_0
theorem p0aRoots : dagCheckRoots p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) p0aWitnesses (dagRef 830 p0aStates p0aMoves p0aLinks 0) p0aStock 10 = true := p0aRootAll
theorem p0aKnown : Known p0aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a5b6bLower) p0a5a6bLower) p0a5b6aLower) p0a3a4bLower) p0a1a4bLower) p0a1a6bLower) p0a4aLower) p0a1a5bLower) p0a4bLower) p0a2a6aLower) p0a3b4aLower) p0a2a5aLower) p0a3aLower) p0a6aLower) p0a1a3bLower) p0a3bLower) p0a5aLower) p0a2aLower) p0a6bLower) p0a5bLower) p0a1aLower) p0a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aLower : Lower p0aMask p0aStock p0aGoal 11 := by
  apply lowerDag _ _ _ _ p0aAutos _ _ _ p0aKnown _ p0aRoots p0aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0xffffffffffffffffffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6]
def prootFact : Bound := (prootMask,prootStock,12,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [1027, 262659, 524805, 795161, 1053209, 1315882, 1578058]
def prootCuts : List Bound := [p0aFact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 11 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 11 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 0 prootStates prootMoves prootLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_0 : treeBlock 0 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_64 : treeBlock 64 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_0 : treeBlock 0 128 prootRootAt = true := @treeBlock_merge 0 64 64 prootRootAt prootRootAll_0 prootRootAll_64
theorem prootRootAll : treeBlock 0 128 prootRootAt = true := prootRootAll_m1_0
theorem prootNodeAll : treeBlock 0 0 prootCheck = true := rfl
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 11 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 12 := by
  apply lowerDag _ _ _ _ prootAutos _ _ _ prootKnown _ prootRoots prootNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [prootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.not, [17]⟩], 18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15644630658272286188338490765694807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 12 ≤ t := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let target : BitVec 128 := 0x30357000313570013035755575757
  have lower : Lower (fullMask 128) (raw.map BitVec.toNat) target.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 7) raw target 12 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.V_meta_97387__k12

open PEqualNP.Outside.V_meta_97387__k12 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_97387__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15644630658272286188338490765694807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15644630658272286188338490765694807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨⟨exampleCircuit, by simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo],
    by decide +kernel, by decide +kernel⟩, exactLower⟩
