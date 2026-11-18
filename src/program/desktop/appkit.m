#import <AppKit/AppKit.h>

#include <math.h>
#include <stdio.h>

#include "n_desktop.h"

static NSString *n_string(const char *text) {
    return text ? [NSString stringWithUTF8String:text] : nil;
}

@interface NDesktopDocument : NSView
@end

@implementation NDesktopDocument
- (BOOL)isFlipped {
    return YES;
}
@end

@interface NDesktopController : NSObject <NSApplicationDelegate, NSWindowDelegate>
- (instancetype)initWithModel:(const NDesktopModel *)model;
- (void)createWindow;
- (int)verifyActions:(int)count values:(char **)values;
@end

@implementation NDesktopController {
    const NDesktopModel *_model;
    NSWindow *_window;
    NSScrollView *_scroll;
    NSView *_document;
    NSTextField *_heading;
    NSArray<NSTextField *> *_texts;
    NSArray<NSButton *> *_buttons;
    NSDictionary<NSString *, NSButton *> *_buttonByID;
    size_t _state;
}

- (instancetype)initWithModel:(const NDesktopModel *)model {
    self = [super init];
    if (self) _model = model;
    return self;
}

- (void)createWindow {
    NSRect frame = NSMakeRect(0, 0, 640, 420);
    _window = [[NSWindow alloc] initWithContentRect:frame
                                         styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable |
                                                   NSWindowStyleMaskMiniaturizable | NSWindowStyleMaskResizable
                                           backing:NSBackingStoreBuffered
                                             defer:NO];
    _window.title = n_string(_model->title);
    _window.contentMinSize = NSMakeSize(320, 220);
    _window.releasedWhenClosed = NO;
    _window.delegate = self;

    _scroll = [[NSScrollView alloc] initWithFrame:_window.contentView.bounds];
    _scroll.autoresizingMask = NSViewWidthSizable | NSViewHeightSizable;
    _scroll.borderType = NSNoBorder;
    _scroll.hasVerticalScroller = YES;
    _scroll.autohidesScrollers = YES;
    _scroll.scrollerStyle = NSScrollerStyleOverlay;
    _scroll.drawsBackground = YES;
    _scroll.backgroundColor = NSColor.windowBackgroundColor;
    [_window.contentView addSubview:_scroll];
    [self displayScreen:_model->initial];
}

- (void)applicationDidFinishLaunching:(NSNotification *)notification {
    (void)notification;
    [self createWindow];

    NSMenu *menuBar = [[NSMenu alloc] initWithTitle:@""];
    NSMenuItem *appItem = [[NSMenuItem alloc] initWithTitle:_window.title action:nil keyEquivalent:@""];
    NSMenu *appMenu = [[NSMenu alloc] initWithTitle:_window.title];
    [appMenu addItemWithTitle:[@"About " stringByAppendingString:_window.title]
                       action:@selector(orderFrontStandardAboutPanel:)
                keyEquivalent:@""];
    [appMenu addItem:[NSMenuItem separatorItem]];
    [appMenu addItemWithTitle:[@"Quit " stringByAppendingString:_window.title]
                       action:@selector(terminate:)
                keyEquivalent:@"q"];
    appItem.submenu = appMenu;
    [menuBar addItem:appItem];
    NSApp.mainMenu = menuBar;

    [_window center];
    [_window makeKeyAndOrderFront:nil];
    [NSApp activate];
}

- (BOOL)applicationShouldTerminateAfterLastWindowClosed:(NSApplication *)application {
    (void)application;
    return YES;
}

- (void)windowDidResize:(NSNotification *)notification {
    (void)notification;
    [self layoutScreen];
}

- (void)displayScreen:(size_t)state {
    _state = state;
    const NDesktopScreen *screen = &_model->screens[state];

    _document = [[NDesktopDocument alloc] initWithFrame:NSZeroRect];
    _heading = [NSTextField wrappingLabelWithString:n_string(screen->heading)];
    _heading.font = [NSFont systemFontOfSize:26 weight:NSFontWeightSemibold];
    _heading.lineBreakMode = NSLineBreakByCharWrapping;
    _heading.maximumNumberOfLines = 0;
    _heading.accessibilityIdentifier = @"screen-heading";
    [_document addSubview:_heading];

    NSMutableArray<NSTextField *> *texts = [NSMutableArray arrayWithCapacity:screen->text_count];
    for (size_t i = 0; i < screen->text_count; ++i) {
        NSString *text = n_string(screen->texts[i]);
        if (text.length == 0) continue;
        NSTextField *label = [NSTextField wrappingLabelWithString:text];
        label.font = [NSFont systemFontOfSize:14];
        label.textColor = NSColor.secondaryLabelColor;
        label.lineBreakMode = NSLineBreakByCharWrapping;
        label.maximumNumberOfLines = 0;
        label.accessibilityIdentifier = [NSString stringWithFormat:@"screen-text-%zu", i];
        [_document addSubview:label];
        [texts addObject:label];
    }
    _texts = [texts copy];

    NSMutableArray<NSButton *> *buttons = [NSMutableArray arrayWithCapacity:screen->action_count];
    NSMutableDictionary<NSString *, NSButton *> *byID = [NSMutableDictionary dictionaryWithCapacity:screen->action_count];
    for (size_t i = 0; i < screen->action_count; ++i) {
        const NDesktopAction *action = &screen->actions[i];
        NSString *identifier = n_string(action->id);
        NSString *label = n_string(action->label);
        NSButton *button = [NSButton buttonWithTitle:label target:self action:@selector(choose:)];
        button.identifier = identifier;
        button.accessibilityIdentifier = identifier;
        button.accessibilityLabel = label;
        button.toolTip = label;
        button.lineBreakMode = NSLineBreakByTruncatingTail;
        if (action->is_link) {
            button.bordered = NO;
            button.accessibilityRole = NSAccessibilityLinkRole;
            button.attributedTitle = [[NSAttributedString alloc] initWithString:label attributes:@{
                NSFontAttributeName: button.font ?: [NSFont systemFontOfSize:NSFont.systemFontSize],
                NSForegroundColorAttributeName: NSColor.linkColor,
                NSUnderlineStyleAttributeName: @(NSUnderlineStyleSingle)
            }];
        } else if (action->primary) {
            button.bezelColor = NSColor.controlAccentColor;
            button.keyEquivalent = @"\r";
            button.keyEquivalentModifierMask = 0;
        }
        [buttons addObject:button];
        byID[identifier] = button;
        [_document addSubview:button];
    }
    _buttons = [buttons copy];
    _buttonByID = [byID copy];

    _scroll.documentView = _document;
    [self layoutScreen];
    [_scroll.contentView scrollToPoint:NSZeroPoint];
    [_scroll reflectScrolledClipView:_scroll.contentView];
}

static CGFloat layout_label(NSTextField *label, CGFloat x, CGFloat y, CGFloat width) {
    label.preferredMaxLayoutWidth = width;
    CGFloat height = ceil([label sizeThatFits:NSMakeSize(width, CGFLOAT_MAX)].height);
    label.frame = NSMakeRect(x, y, width, height);
    return y + height;
}

- (void)layoutScreen {
    if (!_document) return;
    NSSize viewport = _scroll.contentView.bounds.size;
    CGFloat width = MAX(1, MIN(544, viewport.width - 48));
    CGFloat left = floor((viewport.width - width) / 2);
    CGFloat top = layout_label(_heading, left, 28, width);
    for (NSTextField *label in _texts) {
        top = layout_label(label, left, top + 10, width);
    }
    if (_buttons.count > 0) top += 20;
    for (NSButton *button in _buttons) {
        NSSize fitting = button.intrinsicContentSize;
        CGFloat height = MAX(28, ceil(fitting.height));
        button.frame = NSMakeRect(left, top, MIN(width, MAX(80, ceil(fitting.width))), height);
        top += height + 8;
    }
    [_document setFrameSize:NSMakeSize(viewport.width, MAX(viewport.height, top + 28))];
}

- (void)choose:(NSButton *)button {
    NSString *identifier = button.identifier;
    if (!identifier || _buttonByID[identifier] != button) return;
    size_t destination = n_desktop_transition(_model, _state, identifier.UTF8String);
    if (destination != SIZE_MAX) [self displayScreen:destination];
}

- (BOOL)verifyCurrentScreen {
    const NDesktopScreen *screen = &_model->screens[_state];
    NSArray<NSView *> *subviews = _document.subviews;
    if (![_heading.stringValue isEqualToString:n_string(screen->heading)] ||
        _buttons.count != screen->action_count ||
        subviews.count != 1 + _texts.count + screen->action_count || subviews.firstObject != _heading) {
        return NO;
    }
    NSUInteger textIndex = 0;
    for (size_t i = 0; i < screen->text_count; ++i) {
        NSString *text = n_string(screen->texts[i]);
        if (text.length == 0) continue;
        if (textIndex >= _texts.count) return NO;
        NSTextField *label = _texts[textIndex];
        if (subviews[1 + textIndex] != label || ![label.stringValue isEqualToString:text] ||
            ![label.accessibilityIdentifier isEqualToString:[NSString stringWithFormat:@"screen-text-%zu", i]] ||
            label.maximumNumberOfLines != 0 || label.lineBreakMode != NSLineBreakByCharWrapping) return NO;
        ++textIndex;
    }
    if (textIndex != _texts.count) return NO;

    for (size_t i = 0; i < screen->action_count; ++i) {
        const NDesktopAction *action = &screen->actions[i];
        NSButton *button = _buttons[i];
        NSString *identifier = n_string(action->id);
        if (!button.enabled || button.target != self || button.action != @selector(choose:) ||
            subviews[1 + _texts.count + i] != button ||
            ![button.title isEqualToString:n_string(action->label)] ||
            ![button.accessibilityIdentifier isEqualToString:identifier] ||
            _buttonByID[identifier] != button ||
            ([button.accessibilityRole isEqualToString:NSAccessibilityLinkRole] != action->is_link) ||
            button.bordered == action->is_link ||
            ([button.keyEquivalent isEqualToString:@"\r"] != action->primary) ||
            (action->primary && button.keyEquivalentModifierMask != 0)) {
            return NO;
        }
    }

    const NSSize sizes[] = {NSMakeSize(320, 220), NSMakeSize(640, 420)};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(*sizes); ++i) {
        [_window setContentSize:sizes[i]];
        [self layoutScreen];
        if (NSWidth(_document.frame) != NSWidth(_scroll.contentView.bounds) ||
            NSHeight(_document.frame) < NSHeight(_scroll.contentView.bounds)) return NO;
        CGFloat bottom = 0;
        for (NSView *view in subviews) {
            NSRect frame = view.frame;
            if (NSIsEmptyRect(frame) || !NSContainsRect(_document.bounds, frame) || NSMinY(frame) < bottom) return NO;
            if ([view isKindOfClass:NSTextField.class] &&
                [(NSTextField *)view sizeThatFits:NSMakeSize(NSWidth(frame), CGFLOAT_MAX)].height > NSHeight(frame)) {
                return NO;
            }
            bottom = NSMaxY(frame);
        }
    }
    return YES;
}

- (int)verifyActions:(int)count values:(char **)values {
    [self createWindow];
    for (size_t state = 0; state < _model->screen_count; ++state) {
        [self displayScreen:state];
        if (![self verifyCurrentScreen]) {
            fprintf(stderr, "AppKit verification failed for screen %s.\n", _model->screens[state].id);
            return 2;
        }
    }

    [self displayScreen:_model->initial];
    NSMutableArray<NSString *> *screens = [NSMutableArray arrayWithObject:n_string(_model->screens[_state].id)];
    for (int i = 0; i < count; ++i) {
        NSString *identifier = n_string(values[i]);
        NSButton *button = identifier ? _buttonByID[identifier] : nil;
        size_t destination = n_desktop_transition(_model, _state, values[i]);
        if (!button || destination == SIZE_MAX) {
            fprintf(stderr, "Action %s is unavailable on screen %s.\n", values[i], _model->screens[_state].id);
            return 2;
        }
        [button performClick:nil];
        if (_state != destination || ![self verifyCurrentScreen]) {
            fprintf(stderr, "AppKit verification failed after action %s.\n", values[i]);
            return 2;
        }
        NSView *currentDocument = _document;
        [NSApp sendAction:button.action to:button.target from:button];
        if (_document != currentDocument) {
            fprintf(stderr, "AppKit accepted a stale control for %s.\n", values[i]);
            return 2;
        }
        [screens addObject:n_string(_model->screens[_state].id)];
    }

    NSDictionary *report = @{@"screens": screens, @"final": screens.lastObject};
    NSError *error = nil;
    NSData *json = [NSJSONSerialization dataWithJSONObject:report options:0 error:&error];
    if (!json) {
        fprintf(stderr, "%s\n", error.localizedDescription.UTF8String);
        return 2;
    }
    fwrite(json.bytes, 1, json.length, stdout);
    fputc('\n', stdout);
    return 0;
}

@end

int main(int argc, char **argv) {
    @autoreleasepool {
        NSApplication *application = [NSApplication sharedApplication];
        NDesktopController *controller = [[NDesktopController alloc] initWithModel:&n_desktop];
        if (argc >= 2 && strcmp(argv[1], "--verify-ui") == 0) {
            [application setActivationPolicy:NSApplicationActivationPolicyAccessory];
            return [controller verifyActions:argc - 2 values:argv + 2];
        }

        [application setActivationPolicy:NSApplicationActivationPolicyRegular];
        application.delegate = controller;
        [application run];
        return 0;
    }
}
