let Owner;
{
  function parentOwner() {
    const root = class { constructor(first, second) { } };
    const generic = class {};
    return {__default: class {}, NativeRoot: root, NativeGeneric: generic};
  }
  const parent = parentOwner(), parentRefined = parentOwner();
  const selected = parent;
  const root = selected.NativeRoot, generic = selected.NativeGeneric;
  const rootPrototype = root.prototype;
  function owner() {
    const view = class {};
    const result = {__default: class {}, NativeView: view};
    result.NativeViewer = class {
      static Make() { return new this(); }
      Twice() { return root.Twice(this); }
      Seed() { return root.Seed(this); }
      Value() { return view.Value(this); }
      Echo(value) { return generic.Echo(this, value); }
      get Token() { return root.Token(this); }
      _parentTraits() { return [root, generic, view]; }
    };
    return result;
  }
  const child = owner(), refined = owner();
  Owner = {Tools: {Check() {
    if (selected.NativeRoot !== root || selected.NativeGeneric !== generic ||
        root.prototype !== rootPrototype || root.length !== 2 ||
        typeof root.Twice !== 'function' || typeof generic.Echo !== 'function' ||
        child.NativeView === refined.NativeView) throw new Error('producer identity or companion lost');
    return true;
  }}};
  globalThis.issue466AncestorOwners = {ForeignParent: parent, ForeignParentRefined: parentRefined, ForeignChild: child, ForeignRefined: refined};
}
