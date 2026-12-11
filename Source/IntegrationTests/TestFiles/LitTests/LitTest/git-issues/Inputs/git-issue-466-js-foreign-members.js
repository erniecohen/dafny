// Preserve identities and prototypes captured before generated initialization.
let Qualified = {Owner: {OuterMarker: class {}, Marker: class {}, Box: class {
  constructor(value) { this.number = value; }
  Put(value) { this.number = value; }
  Read() { return this.number; }
  static Make(value) { return new this(value); }
}}};
let ForeignOutside = {NativeRoot: class { constructor(first, second) { } }};
let ForeignB, ForeignRefined, ForeignFinal;
(() => {
  const root = ForeignOutside.NativeRoot;
  const rootPrototype = root.prototype;
  const box = Qualified.Owner.Box;
  const marker = Qualified.Owner.Marker;
  function owner() {
    const result = {__default: class {}, NativeView: class { constructor(token) { } }, NativeGeneric: class {}};
    const view = result.NativeView, generic = result.NativeGeneric;
    const viewPrototype = view.prototype;
    result.NativeViewer = class {
      constructor(value) { this.value = value; }
      static Make(value) { return new this(value); }
      Read() {
        if (ForeignOutside.NativeRoot !== root || root.prototype !== rootPrototype ||
            result.NativeView !== view || view.prototype !== viewPrototype ||
            result.NativeGeneric !== generic || Qualified.Owner.Box !== box ||
            view.name !== 'NativeView' || view.length !== 1 || root.length !== 2 ||
            typeof Object.getOwnPropertyDescriptor(view, 'GeneratedMark').get !== 'function') throw new Error("native identity or prototype replaced");
        return this.value;
      }
      Twice() { return root.Twice(this); }
      Three() { return result.Generated.Three(this); }
      Next(n) { return view.Next(this, n); }
      Value() { return view.Value(this); }
      OutsideOne() { return Qualified.Owner.OuterMarker.OutsideOne(this); }
      One() { return marker.One(this); }
      Echo(value) { return generic.Echo(this, value); }
      get Token() { return root.Token(this); }
      get Stamp() { return view.Stamp(this); }
      _parentTraits() { return [root, Qualified.Owner.OuterMarker, result.Left, result.Right, result.Generated, view, generic, marker]; }
    };
    return result;
  }
  ForeignB = owner(); ForeignRefined = owner(); ForeignFinal = owner();
  ForeignOutside.NativeObject = value => ForeignB.NativeViewer.Make(value);
  globalThis.issue466Owners = {ForeignOutside, ForeignB, ForeignRefined, ForeignFinal};
})();
